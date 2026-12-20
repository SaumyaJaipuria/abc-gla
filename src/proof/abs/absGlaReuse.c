/**CFile****************************************************************

  FileName    [absGlaReuse.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Abstraction package.]

  Synopsis    [Scalable gate-level abstraction with abstraction reuse]

  Author      [Saumya Jaipuria]
  
  Affiliation [Indian Statistical Institute]

  Date        [Ver. 1.0. Started - October 28, 2026.]

  Revision    []

***********************************************************************/

// SAUMYA: For decomposition START
#include "aig/gia/gia.h"            
#include "aig/aig/aig.h"
#include "aig/gia/giaAig.h"     // For Gia_ManToAigSimple / Gia_ManFromAigSimple
#include <unistd.h>
#include <signal.h>             // for SIGKILL
#include <sys/types.h>
#include <sys/wait.h>
// SAUMYA: For decomposition END

#include "base/main/main.h"
#include "sat/cnf/cnf.h"
#include "sat/bsat/satSolver2.h"
#include "bool/kit/kit.h"
#include "abs.h"
#include "absRef.h"
//#include "absRef2.h"

ABC_NAMESPACE_IMPL_START



////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

typedef enum { GLR_DEC_NONE = 0, GLR_DEC_OR, GLR_DEC_POSPLIT } Glr_Dec_t;
static int Ga2_DumpRun = 0, Ga2_DumpRst = 0;

//SAUMYA: To maintain the probe details of each subproperty
typedef struct Glr_Probe_t_ Glr_Probe_t;
struct Glr_Probe_t_
{
    int retVal;                 // return value of the probe (0 = UNSAT, 1 = SAT, -1 = UNKNOWN)
    int nFrames;                // number of frames unrolled in the probe
    int nConfs;                // number of conflicts in the probe
    int nCexes;                 // number of counter-examples in the probe
    int nAbs;                   // number of abstraction objects in the probe
    Vec_Ptr_t * vFlopNames;     // flops included in the abstraction for the probe
};
static Glr_Probe_t * Glr_Probe = NULL; // global variable to save the probe details of each subproperty


typedef struct Glr_Man_t_ Glr_Man_t;
struct Glr_Man_t_
{
    Gia_Man_t * pOrig;          // The original network
    Gia_Man_t * pDecomp;        // Decomposed network with multiple POs ( NULL if no decomposition is performed )
    Glr_Dec_t DecType;          // Type of decomposition used
    Vec_Int_t * vPoPicked;      // Vector to hold the PO ids of the solved POs in the decomposed network
    Vec_Int_t * vPoSizes;       // Vector to hold the sizes of all POs in the decomposed network
    Glr_Probe_t * pSubs;          // Array of structures to hold the probe details of each sub-property
};

// SAUMYA: To save details for restart
typedef struct Ga2_Saved_t_ Ga2_Saved_t;
struct Ga2_Saved_t_
{
    sat_solver2 *  pSat;         // incremental SAT solver
    int            nSatVars;     // the number of SAT variables
    Vec_Ptr_t *    vFlopNames;   // flops included in the abstraction
    int            nFrames;      // frames unrolled in pSat
    Vec_Int_t *    vTriples;     // (GIA ID, frame, literal id) for each GIA object, literal id >= 2 
    Vec_Int_t *    vAbsIds;      // GIA IDs of the vAbs after the stall rollback (const0 excluded)
};
Ga2_Saved_t * Ga2_SavedState = NULL; // global variable to save the state of abstraction for restart



// SAUMYA: To maintain the frame time for PO and each sub-property
static Vec_Vec_t * Glr_vFrameTime = NULL;    // indexed by the property id, each entry is a vector of frame times for the property and its sub-properties
static Vec_Vec_t * Glr_vFrameConf = NULL;    // indexed by the property id, each entry is a vector of frame conflicts for the property and its sub-properties
static int Glr_iCurrProp = 0;            // ID of the current property - 0 for property and (1+i) for the ith sub-property 
static int Glr_nOrigBoost = 0;           // Count how many times the original property was stalled in the same frame
static int Glr_iOrigStallFrame = -1; // frame number of the last stall for the original property
static double Glr_BoostStep = 2;         // Boost factor for the original property when stalled

static Vec_Int_t * Glr_vEncoded = NULL;      // GIA ID is set to 1, if already encoded in the reused solver
static int Glr_nFramesEnc = 0;               // skip applies only to frames 0..Glr_nFramesEnc-1

typedef struct Ga2_Man_t_ Ga2_Man_t; // manager
struct Ga2_Man_t_
{
    // user data
    Gia_Man_t *    pGia;         // working AIG manager
    Abs_Par_t *    pPars;        // parameters
    // markings 
    Vec_Ptr_t *    vCnfs;        // for each object: CNF0, CNF1
    // abstraction
    Vec_Int_t *    vIds;         // abstraction ID for each GIA object
    Vec_Int_t *    vProofIds;    // mapping of GIA objects into their proof IDs
    Vec_Int_t *    vAbs;         // array of abstracted objects
    Vec_Int_t *    vValues;      // array of objects with abstraction ID assigned
    int            nProofIds;    // the counter of proof IDs
    int            LimAbs;       // limit value for starting abstraction objects
    int            LimPpi;       // limit value for starting PPI objects
    int            nMarked;      // total number of marked nodes and flops
    int            fUseNewLine;  // remember that you used new line
    // refinement
    Rnm_Man_t *    pRnm;         // refinement manager
//    Rf2_Man_t *    pRf2;         // refinement manager
    // SAT solver and variables
    Vec_Ptr_t *    vId2Lit;      // mapping, for each timeframe, of object ID into SAT literal
    sat_solver2 *  pSat;         // incremental SAT solver
    int            nSatVars;     // the number of SAT variables
    int            nCexes;       // the number of counter-examples
    int            nObjAdded;    // objs added during refinement
    int            nPdrCalls;    // count the number of concurrent calls
    // hash table
    int *          pTable;
    int            nTable;
    int            nHashHit;
    int            nHashMiss;
    int            nHashOver;
    // temporaries
    Vec_Int_t *    vLits;
    Vec_Int_t *    vIsopMem;
    char * pSopSizes, ** pSops;  // CNF representation
    // statistics  
    abctime        timeStart;
    abctime        timeInit;
    abctime        timeSat;
    abctime        timeUnsat;
    abctime        timeCex;
    abctime        timeOther;
};




static inline int         Ga2_ObjId( Ga2_Man_t * p, Gia_Obj_t * pObj )           { return Vec_IntEntry(p->vIds, Gia_ObjId(p->pGia, pObj));                                                  }
static inline Vec_Int_t * Ga2_MapFrameMap( Ga2_Man_t * p, int f )                { return (Vec_Int_t *)Vec_PtrEntry( p->vId2Lit, f );                                                       }
// returns literal of this object, or -1 if SAT variable of the object is not assigned
static inline int Ga2_ObjFindLit( Ga2_Man_t * p, Gia_Obj_t * pObj, int f )  
{ 
//    int Id = Ga2_ObjId(p,pObj);
    assert( Ga2_ObjId(p,pObj) >= 0 && Ga2_ObjId(p,pObj) < Vec_IntSize(p->vValues) );
    return Vec_IntEntry( Ga2_MapFrameMap(p, f), Ga2_ObjId(p,pObj) );
}

static inline Vec_Int_t * Ga2_ObjCnf0( Ga2_Man_t * p, Gia_Obj_t * pObj )         { assert(Ga2_ObjId(p,pObj) >= 0); return (Vec_Int_t *)Vec_PtrEntry( p->vCnfs, 2*Ga2_ObjId(p,pObj)   );                  }
static inline Vec_Int_t * Ga2_ObjCnf1( Ga2_Man_t * p, Gia_Obj_t * pObj )         { assert(Ga2_ObjId(p,pObj) >= 0); return (Vec_Int_t *)Vec_PtrEntry( p->vCnfs, 2*Ga2_ObjId(p,pObj)+1 );                  }
static inline int         Ga2_ObjIsAbs0( Ga2_Man_t * p, Gia_Obj_t * pObj )       { assert(Ga2_ObjId(p,pObj) >= 0); return Ga2_ObjId(p,pObj) >= 0         && Ga2_ObjId(p,pObj) < p->LimAbs;  }
static inline int         Ga2_ObjIsLeaf0( Ga2_Man_t * p, Gia_Obj_t * pObj )      { assert(Ga2_ObjId(p,pObj) >= 0); return Ga2_ObjId(p,pObj) >= p->LimAbs && Ga2_ObjId(p,pObj) < p->LimPpi;  }
static inline int         Ga2_ObjIsAbs( Ga2_Man_t * p, Gia_Obj_t * pObj )        { return Ga2_ObjId(p,pObj) >= 0 &&  Ga2_ObjCnf0(p,pObj);                                                   }
static inline int         Ga2_ObjIsLeaf( Ga2_Man_t * p, Gia_Obj_t * pObj )       { return Ga2_ObjId(p,pObj) >= 0 && !Ga2_ObjCnf0(p,pObj);                                                   }
// SAUMYA: To check for remaining time
static inline int         Glr_TimeLeft( abctime clkStop )                        
{  
    abctime clk = Abc_Clock();
    if ( clk >= clkStop )
        return 0;
    return (int)( (clkStop - clk) / CLOCKS_PER_SEC );   
}

extern void Ga2_ManAddToAbsOneStatic(  Ga2_Man_t * p, Gia_Obj_t * pObj, int f, int fUseId );
extern Ga2_Man_t * Ga2_ManStart( Gia_Man_t * pGia, Abs_Par_t * pPars );
extern char * Ga2_GlaGetFileName( Ga2_Man_t * p, int fAbs );
extern void Ga2_ManReportMemory( Ga2_Man_t * p );
extern void Ga2_ManAddAbsClauses( Ga2_Man_t * p, int f );
extern void Gia_Ga2SendAbsracted( Ga2_Man_t * p, int fVerbose );
extern Vec_Int_t * Ga2_ManRefine( Ga2_Man_t * p );
extern void Ga2_ManAbsPrintFrame( Ga2_Man_t * p, int nFrames, int nConfls, int nCexes, abctime Time, int fFinal );
extern void Ga2_ManAddToAbs( Ga2_Man_t * p, Vec_Int_t * vToAdd );
extern void Ga2_ManShrinkAbs( Ga2_Man_t * p, int nAbs, int nValues, int nSatVars );
extern Vec_Int_t * Ga2_ManAbsTranslate( Ga2_Man_t * p );
extern void Ga2_GlaDumpAbsracted( Ga2_Man_t * p, int fVerbose );
extern void Ga2_ManReportMemory( Ga2_Man_t * p );
extern void Ga2_ManStop( Ga2_Man_t * p );
extern void Ga2_ManRestart( Ga2_Man_t * p );
extern void Gia_Ga2SendCancel( Ga2_Man_t * p, int fVerbose );
extern Vec_Int_t * Ga2_ManAbsDerive( Gia_Man_t * p );

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

static double Glr_OrigBoostFactor()
{
    double f = 1.0;
    int i;
    if ( Glr_iCurrProp != 0 )
        return f;
    for (i = 0; i < Glr_nOrigBoost; i++)
        f *= Glr_BoostStep;
    return f;
}

static int Glr_OrigBoostApply( int Base )
{
    double res;
    if ( Glr_iCurrProp != 0 )
        return Base;
    res = (double) Base * Glr_OrigBoostFactor();
    return res > 0x7FFFFFFF ? 0x7FFFFFFF : (int) res;
}

// SAUMYA: To check if the current property is stalled, by comparing the time taken for the current frame with the median of the previous frames
static int Glr_GetFrameTimeMedian( int Id )
{
    int G = 3, nWarmup = 4, med, medBoost, nMinMs = 120000, nRecorded = 0, q3; // 2 minutes
    Vec_Int_t * vTimes;

    // No comparison when exploring first few frames
    if ( Glr_vFrameTime != NULL && Vec_VecSize( Glr_vFrameTime ) > Id )
        nRecorded = Vec_IntSize( Vec_VecEntryInt(Glr_vFrameTime, Id) );
    
    if ( nRecorded < nWarmup )
    {
        medBoost = Glr_OrigBoostApply( nMinMs );
        Abc_Print( 1, "\tFrameTimeArray -- Frame Times for Property %d : %d ms\n", Id, medBoost );
        return medBoost;
    }

    vTimes = Vec_IntDup( Vec_VecEntryInt( Glr_vFrameTime, Id ) );
    Vec_IntSort( vTimes, 0 );
    // Abc_Print( 1, "\tFrameTimeArray -- Frame Times for Property %d : ", Id );
    // Vec_IntForEachEntry( vTimes, med, i )
    //     Abc_Print( 1, "\tFrame %d : %d ms", i, med );
    // Abc_Print( 1, "\n" );
    med = Vec_IntEntry( vTimes, Vec_IntSize(vTimes)/2 );
    q3 = Vec_IntEntry( vTimes, 3*Vec_IntSize(vTimes)/4 );
    medBoost = Glr_OrigBoostApply( Abc_MaxInt( (int)(G * med), q3 ) );  
    Abc_Print( 1, "\tMedian of previous frames = %d ms. 3rd quartile = %d,  Our Metric = %d ms (boost = x%0.2f)\n", med, q3, medBoost, Glr_OrigBoostFactor() );
    Vec_IntFree( vTimes );
    return medBoost; // Return the maximum of G * median and nMinMs
}


// SAUMYA: Stall condition based on number of conflicts in the current frame
static int Glr_GetFrameConfMedian( int Id )
{
    int G = 3, nWarmup = 4, med, medBoost, nMinConf = 1000, nRecorded = 0, q3; 
    Vec_Int_t * vConfs;

    // No comparison when exploring first few frames
    if ( Glr_vFrameConf != NULL && Vec_VecSize( Glr_vFrameConf ) > Id  )
        nRecorded = Vec_IntSize( Vec_VecEntryInt(Glr_vFrameConf, Id) );
    
    if ( nRecorded < nWarmup )
    {
        medBoost = Glr_OrigBoostApply( nMinConf );
        Abc_Print( 1, "\tFrameConfArray -- Frame Conflicts budget for Property %d : %d\n", Id, medBoost );
        return medBoost;
    }

    vConfs = Vec_IntDup( Vec_VecEntryInt( Glr_vFrameConf, Id ) );
    Vec_IntSort( vConfs, 0 );
    med = Vec_IntEntry( vConfs, Vec_IntSize(vConfs)/2 );
    q3 = Vec_IntEntry( vConfs, 3*Vec_IntSize(vConfs)/4 );
    medBoost = Glr_OrigBoostApply( Abc_MaxInt( (int)(G * med), q3 ) );
    Abc_Print( 1, "\tMedian of previous frames = %d. 3rd quartile = %d, Our Metric = %d confs (boost = x%0.2f)\n", med, q3, medBoost, Glr_OrigBoostFactor() );
    Vec_IntFree( vConfs );
    return medBoost; // Return the maximum of G * median and nMinConf
}

// SAUMYA: conflict budget = conflicts of the last 2 proved frames.
// -1 (no budget) if < 2 frames recorded, or if the original property is re-solving the frame it last stalled on
static int Glr_GetConfBudget( int Id )
{
    Vec_Int_t * vConfs;
    int n, i, budget = 0;
    if ( Glr_vFrameConf == NULL || Vec_VecSize(Glr_vFrameConf) <= Id )
        return -1;
    vConfs = Vec_VecEntryInt( Glr_vFrameConf, Id );
    // To take the sum of recent 2 frame conflicts and send it as the budget
    // if ( (n = Vec_IntSize(vConfs)) < 2 )
    //     return -1;
    // n = Vec_IntEntry(vConfs, n-1) + Vec_IntEntry(vConfs, n-2);
    // return (n > 0) ? Abc_MaxInt(n, 500) : -1 ;
    // To take the sum of all frame conflicts and send it as the budget
    Vec_IntForEachEntry( vConfs, n, i )
        budget += n;
    
    return ( budget > 0 ) ? budget : -1 ;
}


// SAUMYA: time budget = time of the last 2 proved frames.
// -1 (no budget) if < 2 frames recorded, or if the original property is re-solving the frame it last stalled on
static int Glr_GetTimeBudget( int Id )
{
    Vec_Int_t * vFrameTime;
    int n, i, budget = 0;
    if ( Glr_vFrameTime == NULL || Vec_VecSize(Glr_vFrameTime) <= Id )
        return -1;
    vFrameTime = Vec_VecEntryInt( Glr_vFrameTime, Id );
    // To take the sum of recent 2 frame times and send it as the budget
    // if ( (n = Vec_IntSize(vFrameTime)) < 2 )
    //     return -1;
    // n = Vec_IntEntry(vFrameTime, n-1) + Vec_IntEntry(vFrameTime, n-2);
    // return (n > 0) ? Abc_MaxInt(n, 100) : -1 ;
    // To take the sum of all frame times and send it as the budget
    Vec_IntForEachEntry( vFrameTime, n, i )
        budget += n;

    // We let nothing be considered as a stall for the first 2 minutes
    return ( budget > 0 ) ? budget : -1 ;
}

static void Glr_OrigBoostNoteStall( int f)
{
    if ( Glr_iCurrProp != 0 )
        return;
    Glr_nOrigBoost = ( f == Glr_iOrigStallFrame ) ? Abc_MinInt( Glr_nOrigBoost + 1, 10 ) : 1;
    Glr_iOrigStallFrame = f;
}

// SAUMYA: To drop the frame time and frame conflicts for a property and its sub-properties, when the property is solved 
static void Glr_VecDropLevel( Vec_Vec_t * v, int k )
{
    int j;

    if (  v == NULL || Vec_VecSize(v) <= k )
        return;
    Vec_IntFree( Vec_VecEntryInt(v, k) );
    for ( j = k; j + 1 < v->nSize; j++ )
        v->pArray[j] = v->pArray[j+1];
    v->nSize--;
}

/**Function*************************************************************

  Synopsis    [Assign name to each CI]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Glr_ManAssignNames( Gia_Man_t * p )
{
    char buffer[100];
    int i;

    if ( p->vNamesIn == NULL)
        p->vNamesIn = Vec_PtrAlloc( Gia_ManCiNum(p) );
    
    while ( Vec_PtrSize(p->vNamesIn) < Gia_ManCiNum(p) )
        Vec_PtrPush( p->vNamesIn, NULL );

    for ( i = 0; i < Gia_ManCiNum(p); i++ )
    {
        if ( Vec_PtrEntry(p->vNamesIn, i) != NULL )
            continue;
        if ( i < Gia_ManPiNum(p) )
            sprintf( buffer, "PI%d", i );
        else
            sprintf( buffer, "FF%d", i - Gia_ManPiNum(p) );
        Vec_PtrWriteEntry( p->vNamesIn, i, Abc_UtilStrsav(buffer) );
    }

    // for ( i = 0; i < Gia_ManCiNum(p); i++ )
    //     printf( "CI %d : %s\n", i, (char *)Vec_PtrEntry(p->vNamesIn, i) );
}


/**Function*************************************************************

  Synopsis    [Decompose the original PO into multiple POs]

  Description [Decompose the network by expanding the OR gates from the PO towards PI in DFS manner, with at most maxPOs number of POs]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Glr_CollectTopOr_DFS( Gia_Man_t * p, int iRoot, int nMaxPOs, Vec_Int_t * vSuper )
{
    Vec_Int_t * vStack = Vec_IntAlloc( 16 );
    Gia_Obj_t * pObj;
    int iObj, iLit;

    Vec_IntClear( vSuper );
    Vec_IntPush( vStack, iRoot );           // Push the root literal onto the stack
    while ( Vec_IntSize(vStack) > 0 )
    {
        iLit = Vec_IntPop( vStack );          // Pop the top literal from the stack
        iObj = Abc_Lit2Var(iLit);             // Get the object index
        pObj = Gia_ManObj( p, iObj );         // Get the object
        // When we do not expand a node
        // If the literal is complemented
        // the object is not an AND gate
        // it is an XOR gate (as decomposing a XOR b into a OR b is not correct)
        // the number of POs exceeds the limit, then push the literal onto the vSuper vector
        if ( Abc_LitIsCompl(iLit) || !Gia_ObjIsAnd(pObj) || Gia_ObjIsXor(pObj) || ((nMaxPOs > 0) && (Vec_IntSize(vSuper) + Vec_IntSize(vStack) + 2 > nMaxPOs) ) )
        {
            Vec_IntPush( vSuper, iLit );       // If the literal is complemented, or the object is not an AND gate, or it is an XOR gate, or the number of POs exceeds the limit, then push the literal onto the vSuper vector
            continue;
        }
        Vec_IntPush( vStack, Gia_ObjFaninLit1(pObj, iObj) );  // Push the fanin literals onto the stack (first FanIn1, then FanIn0)
        Vec_IntPush( vStack, Gia_ObjFaninLit0(pObj, iObj) );
    }
    Vec_IntFree( vStack );
}

Gia_Man_t *  Glr_ManOrDecompose( Gia_Man_t * p, int nMaxPOs)
{
    // To create the new decomposed detwork
    Gia_Man_t * pNew;           
    Gia_Obj_t * pObj;
    Vec_Int_t * vSuper = Vec_IntAlloc( 100 );               // To store the literals corresponding to the decomposed PO
    int i, iLit, iDriver;     

    iDriver = Gia_ObjFaninLit0p( p, Gia_ManPo(p, 0) );      // To get the literal driving the PO
    assert( Gia_ManPoNum(p) == 1 );                         // The original network should have only one PO

    if ( Abc_LitIsCompl(iDriver) )                          // Check recursively if the driver is an OR gate, and if yes, decompose it into multiple POs
    {
        Glr_CollectTopOr_DFS( p, Abc_LitNot(iDriver), nMaxPOs, vSuper );
        Vec_IntUniqify( vSuper );                           // Remove duplicates from the vSuper vector
    }
    else
        Vec_IntPush( vSuper, Abc_LitNot(iDriver) );         // If the driver is not an OR gate, push the complemented literal onto the vSuper vector

    Gia_ManFillValue( p );                                   // Clean the values of the original network (removes temporary mapping
    
    pNew = Gia_ManStart( Gia_ManObjNum(p) + Vec_IntSize(vSuper) );                  // Create a new network with the same number of objects as the original network
    pNew->pName = Abc_UtilStrsav( p->pName );                 // Copy the name of the original network to the new network
    pNew->pSpec = Abc_UtilStrsav( p->pSpec );                 // Copy the spec of the original network to the new network

    Gia_ManConst0(p)->Value = 0;                              // Set the value of the constant 0 node to 0
    Gia_ManForEachCi( p, pObj, i )                            // For each CI in the original network, copy it to the new network and set its value to its index
    {
        pObj->Value = Gia_ManAppendCi(pNew);                  // Append the CI to the new network and set its value to its index
    }
    Gia_ManForEachAnd( p, pObj, i )                          // For each AND gate in the original network, copy it to the new network and set its value to its index
    {
        if ( Gia_ObjIsXor(pObj) )                                  // If the AND gate is an XOR gate, skip it
            pObj->Value = Gia_ManAppendXor( pNew, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj) );  // Append the XOR gate to the new network and set its value to its index
        else
            pObj->Value = Gia_ManAppendAnd( pNew, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj) );  // Append the AND gate to the new network and set its value to its index
    }
    // For each literal in the vSuper vector, append it as a PO to the new network
    Vec_IntForEachEntry( vSuper, iLit, i )                    
        Gia_ManAppendCo( pNew, Abc_LitNotCond( Gia_ManObj(p, Abc_Lit2Var(iLit))->Value, !Abc_LitIsCompl(iLit) ) );          // Append the complemented literal as a PO to the new network
    Gia_ManForEachRi( p, pObj, i )                            // For each register input in the original network, append it as a PO to the new network
        Gia_ManAppendCo( pNew, Gia_ObjFanin0Copy(pObj) );     // Append the complemented value of the register input as a PO to the new network
    Gia_ManSetRegNum( pNew, Gia_ManRegNum(p) );               // Set the number of registers in the new network to be the same as the original network
    Vec_IntFree( vSuper );                                     // Free the vSuper vector
    return pNew;                                               // Return the new decomposed network
}


// A wrapper to perform posplit based decomposition when the input is in Gia_Man_t format
Gia_Man_t * Glr_ManPosplit( Gia_Man_t * p, int nVars, int fVerbose )
{
    extern Aig_Man_t * Aig_ManSplit( Aig_Man_t * p, int nVars, int fVerbose );
    Aig_Man_t * pMan, * pAux;
    Gia_Man_t * pNew;
    pMan = Gia_ManToAigSimple( p );                             // Convert the Gia_Man_t to Aig_Man_t
    pMan = Aig_ManSplit( pAux = pMan, nVars, fVerbose );        // Split the Aig_Man_t into multiple POs
    Aig_ManStop( pAux );                                        // Free the Aig_Man_t
    if ( pMan == NULL )
        return NULL;
    pNew = Gia_ManFromAigSimple( pAux = pMan );                 // Convert the Aig_Man_t back to Gia_Man_t
    Aig_ManStop( pMan );
    return pNew;
}

// Perform timed posplit to avoid wasting entire verification budget in posplit based decomposition
Gia_Man_t * Glr_ManPosplitTimed( Gia_Man_t * p, int nVars, int nTimeSec, int fVerbose )
{
    Gia_Man_t * pNew = NULL;
    abctime clkStop = Abc_Clock() + (abctime)nTimeSec * CLOCKS_PER_SEC;
    int Status, fd;
    pid_t Child;
    // To exchange the decomposed file between the parent and the child process
    char FileName[] = "/tmp/glr_posplit_XXXXXX"; // Temporary file name for the decomposed network

    fflush( stdout );

    if ( (fd = mkstemp(FileName)) == -1 )           // Create a temporary file for the decomposed network
        return NULL;
    close(fd); // Close the file descriptor, we will use the file name to read/write
    Child = fork();

    if ( Child == -1 )
    {
        unlink( FileName );
        return NULL;
    }
    if ( Child == 0 )           // Child Process
    {
        Gia_Man_t * pSplit = Glr_ManPosplit( p, nVars, fVerbose );
        if ( pSplit == NULL )
            _exit( 1 ); 
        Gia_AigerWrite( pSplit, FileName, 0, 0, 0 );    // Write the decomposed network to the temporary file
        _exit( 0 );                                     // Exit the child process
    }
    // Parent process: poll until the child process finishes or the time limit is reached
    while ( waitpid( Child, &Status, WNOHANG ) == 0 )
    {
        if ( Abc_Clock() > clkStop )
        {
            kill( Child, SIGKILL );
            waitpid( Child, &Status, 0 );
            unlink( FileName );
            return NULL;
        }
        usleep( 10000 ); // Sleep for 10 milliseconds
    }


    if ( WIFEXITED(Status) && WEXITSTATUS(Status) == 0 )
        pNew = Gia_AigerRead( FileName, 0, 1, 0 ); // Read the decomposed network from the temporary file
    unlink( FileName ); // Delete the temporary file

    return pNew;
}

Glr_Man_t * Glr_ManDecompose( Gia_Man_t * p, int nMaxPOs, int nTimeSec, int fVerbose )
{
    // Find the number of bits used for binary representation of nMaxPOs
    int nVars = ( nMaxPOs > 1 ) ? ( Abc_Base2Log( nMaxPOs + 1 ) - 1 ) : ( 0 );
    Glr_Man_t * pMan = ABC_CALLOC( Glr_Man_t, 1 );
    Gia_Man_t * pMulti = NULL;
    pMan->pOrig = p;

    pMulti = Glr_ManOrDecompose( p, nMaxPOs );        // Decompose the original PO into multiple POs
    if ( Gia_ManPoNum( pMulti ) > 1 )
    {
        if ( fVerbose )
            Abc_Print( 1, "OR based decomposition performed successfully!!\n" );
        pMan->DecType = GLR_DEC_OR;
    }
    else
    {
        Gia_ManStopP( &pMulti );
        if ( fVerbose )
            Abc_Print( 1, "Performing posplit based decomposition with nVars = %d and time limit = %d seconds\n", nVars, nTimeSec );
        pMulti = Glr_ManPosplitTimed( p, nVars, nTimeSec, fVerbose );        // Decompose the original PO into multiple POs
        if ( pMulti != NULL && Gia_ManPoNum( pMulti ) > 1 )
        {
            pMan->DecType = GLR_DEC_POSPLIT;
            if ( fVerbose )
                Abc_Print( 1, "Posplit based decomposition performed successfully. Number of POs: %d\n", Gia_ManPoNum( pMulti ) );
        }
        else
        {
            Gia_ManStopP( &pMulti );
            pMan->DecType = GLR_DEC_NONE;
        }
    }

    // Check if decomposition altered the Register count or CI count of the original network
    if ( pMulti )
    {
        if ( Gia_ManCiNum( pMulti ) != Gia_ManCiNum( p ) || Gia_ManRegNum( pMulti ) != Gia_ManRegNum( p ) )
        {
            Abc_Print( 1, "Decomposed network has different number of CIs / Regs than the original network!!\n" );
            Gia_ManStopP( &pMulti );
            pMan->DecType = GLR_DEC_NONE;
        }
    }

    // To copy the names of the CIs from the original network to the decomposed network ( decomposition does not touches the PIs and registers )
    if ( pMulti )
    {
        pMulti->vNamesIn = Vec_PtrDupStr( p->vNamesIn );

        // for ( int i = 0; i < Gia_ManCiNum(p); i++ )
        //     printf( "CI %d : %s\n", i, (char *)Vec_PtrEntry(pMulti->vNamesIn, i) );
    }
    
    pMan->pDecomp = pMulti;
    pMan->vPoPicked = pMulti ? Vec_IntStart( Gia_ManPoNum(pMulti) ) : NULL; // Initialize with 0 the vector to hold the PO ids of the solved POs in the decomposed network
    pMan->vPoSizes = pMulti ? Vec_IntStart( Gia_ManPoNum(pMulti) ) : NULL;  // Initialize with 0 the vector to hold the sizes of all POs in the decomposed network
    return pMan;
}




/**Function*************************************************************

  Synopsis    [Add a proven UNSAT sub-property to the decomposed design as a constraint]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Glr_ReorderPOs( Gia_Man_t * p, int iPo )
{
    Gia_Man_t * pNew, * pClean;
    Gia_Obj_t * pObj;
    int i, nC = 0;

    pNew = Gia_ManStart( Gia_ManObjNum(p) );                  // Create a new network with the same number of objects as the original network
    pNew->pName = Abc_UtilStrsav( p->pName );                 // Copy the name of the original network to the new network
    pNew->pSpec = Abc_UtilStrsav( p->pSpec );

    Gia_ManFillValue( p ); // Clean the values of the original network (removes temporary mapping)
    Gia_ManConst0(p)->Value = 0; // Set the value of the constant 0 node to 0
    
    // Adding the flops
    Gia_ManForEachCi( p, pObj, i ) // For each CI in the original network, copy it to the new network and set its value to its index
        pObj->Value = Gia_ManAppendCi(pNew); // Append the CI to the new network and set its value to its index
    
    
    Gia_ManForEachAnd( p, pObj, i ) // For each AND gate in the original network, copy it to the new network and set its value to its index
    {
        assert( !Gia_ObjIsXor(pObj) ); // Ensure that the AND gate is not an XOR gate
        pObj->Value = Gia_ManAppendAnd( pNew, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj) ); // Append the AND gate to the new network and set its value to its index  
    }
    Gia_ManForEachPo( p, pObj, i ) 
    {
        if ( i != iPo )
        { 
            Gia_ManAppendCo( pNew, Gia_ObjFanin0Copy(pObj) ); 
            nC++; // Skip the PO that has already been added
        }
    }

    Gia_ManAppendCo( pNew, Gia_ObjFanin0Copy(Gia_ManPo(p, iPo)) ); // Append the PO to the new network and set its value to its index
    
    Gia_ManForEachRi( p, pObj, i ) // For each register input in the original network, append it as a PO to the new network
        Gia_ManAppendCo( pNew, Gia_ObjFanin0Copy(pObj) ); // Append the complemented value of the register input as a PO to the new network
    
    Gia_ManSetRegNum( pNew, Gia_ManRegNum(p) );

    pClean = Gia_ManCleanup( pNew ); // Clean up the new network to remove any dangling nodes
    Gia_ManStop( pNew );
    return pClean; // Return the cleaned up network
}

Gia_Man_t * Gia_Fold( Gia_Man_t * p, int iPo )
{
    char Buffer[100];
    Gia_Man_t * pNew = Glr_ReorderPOs( p, iPo );
    Gia_Man_t * pRes;
    Aig_Man_t * pFold, * pAig = Gia_ManToAigSimple( pNew );

    assert( Gia_ManPoNum(p) > 1 );
    pAig->nConstrs = 1;
    pFold = Saig_ManDupFoldConstrsFunc( pAig, 0, 0, 0 );
    pRes = Gia_ManFromAigSimple( pFold );
    Aig_ManStop( pFold );
    Aig_ManStop( pAig );
    Gia_ManStop( pNew );

    assert( Gia_ManPiNum(pRes) == Gia_ManPiNum(p) );
    assert( Gia_ManPoNum(pRes) == Gia_ManPoNum(p) - 1 );
    assert( Gia_ManRegNum(pRes) == Gia_ManRegNum(p) + 1 );

    if ( p->vNamesIn )
    {
        assert( Vec_PtrSize(p->vNamesIn) == Gia_ManCiNum(p) );
        pRes->vNamesIn = Vec_PtrDupStr( p->vNamesIn );
        sprintf( Buffer, "GLR_FOLD_%d_%d", Gia_ManPoNum(p), iPo );
        Vec_PtrPush( pRes->vNamesIn, Abc_UtilStrsav(Buffer) );
        assert( Vec_PtrSize(pRes->vNamesIn) == Gia_ManCiNum(pRes) );
    }

    Abc_Print( 1, "Folding PO as constraint %d. New network has %d PIs, %d POs, and %d registers.\n", iPo, Gia_ManPiNum(pRes), Gia_ManPoNum(pRes), Gia_ManRegNum(pRes) );

    return pRes;
}


/**Function*************************************************************

  Synopsis    [To check if decomposition altered the state space, using simulation]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
// Return the flop name
static inline char* Glr_FfName( Gia_Man_t * p, int f )
{
    int iCi = Gia_ManPiNum(p) + f;        // Get the CI index of the flip-flop
    return (char *)Vec_PtrEntry( p->vNamesIn, iCi );  // Return the name of the flip-flop
}


// To check if the original and decomposed networks have the same combinational logic 
// vCiSims: Simulation patterns assigned to combinational inputs
// nWords: Number of words used to represent the simulation patterns for each object
Vec_Wrd_t * Glr_ManCheckComb( Gia_Man_t * p, Vec_Wrd_t * vCiSims, int nWords )
{
    Vec_Wrd_t * vSims = Vec_WrdStart( Gia_ManObjNum(p) * nWords );
    Gia_Obj_t * pObj;
    int i, w;

    assert( p->nMuxes == 0 );                       // Ensure that the network does not contain any MUXes

    Gia_ManForEachCi( p, pObj, i )                  // For each CI in the network, assign the simulation patterns from vCiSims to vSims
        for( w = 0; w < nWords; w++ )
            Vec_WrdWriteEntry( vSims, Gia_ObjId(p, pObj) * nWords + w, Vec_WrdEntry(vCiSims, i * nWords + w) ); // Assign the simulation patterns to the CIs
    
    Gia_ManForEachAnd( p, pObj, i )                 // 
    {
        for ( w = 0; w < nWords; w++ )
        {
            word Sim0 = Vec_WrdEntry(vSims, Gia_ObjFaninId0(pObj, i) * nWords + w);
            word Sim1 = Vec_WrdEntry(vSims, Gia_ObjFaninId1(pObj, i) * nWords + w);
            if ( Gia_ObjFaninC0(pObj) )
                Sim0 = ~Sim0; // If the first fanin is complemented, invert its simulation pattern
            if ( Gia_ObjFaninC1(pObj) )
                Sim1 = ~Sim1; // If the second fanin is complemented, invert its simulation pattern
            Vec_WrdWriteEntry( vSims, i * nWords + w, Gia_ObjIsXor(pObj) ?  Sim0 ^ Sim1 : Sim0 & Sim1 ); // Compute the AND of the fanin simulation patterns and assign it to the AND gate
        }
    }

    Gia_ManForEachCo( p, pObj, i )
    {
        for ( w = 0; w < nWords; w++ )
        {
            word Sim0 = Vec_WrdEntry(vSims, Gia_ObjFaninId0p(p, pObj) * nWords + w);
            Vec_WrdWriteEntry( vSims, Gia_ObjId(p, pObj) * nWords + w, Gia_ObjFaninC0(pObj) ? ~Sim0 : Sim0 ); // Assign the simulation pattern to the CO
        }
    }
    return vSims;
}

// To check if the original and decomposed networks have the same next state function for each flip-flop
// pOrig: Original network
// pDecomp: Decomposed network
// vCiMap: Mapping of CIs from decomposed network to original network ( when NULL, the mapping is assumed to be 1-to-1 )
// nWords: Number of simulation words, for each object
// Returns ( nBadName + nBadFunc ) : Number of flip-flops with different next state functions
int Glr_ManCheckFlops( Gia_Man_t * pOrig, Gia_Man_t * pDecomp, Vec_Int_t * vCiMap, int nWords, int fVerbose )
{
    Vec_Wrd_t * vCiOrig = Vec_WrdStart( Gia_ManCiNum(pOrig) * nWords );
    Vec_Wrd_t * vCiDecomp = Vec_WrdStart( Gia_ManCiNum(pDecomp) * nWords );
    Vec_Wrd_t * vSimOrig, * vSimDecomp;
    int i, w, f, nBadName = 0, nBadFunc = 0;        // nBadName: Count register-name mis-matches, nBadFund: Count register-function mis-matches

    for ( i = 0; i < Vec_WrdSize(vCiOrig); i++ )
        Vec_WrdWriteEntry( vCiOrig, i, Abc_RandomW(0) );                             // Assign random simulation patterns to the original network's CIs
    for ( i = 0; i < Gia_ManCiNum(pDecomp); i++ )
    {
        int iOrig = vCiMap ? Vec_IntEntry( vCiMap, i ) : i;                          // Get the corresponding CI index in the original network
        for ( w = 0; w < nWords; w++ )
            Vec_WrdWriteEntry( vCiDecomp, i * nWords + w, Vec_WrdEntry(vCiOrig, iOrig * nWords + w) );   // Assign the same simulation patterns to the decomposed network's CIs
    }



    vSimOrig = Glr_ManCheckComb( pOrig, vCiOrig, nWords );              // Simulate the original network
    vSimDecomp = Glr_ManCheckComb( pDecomp, vCiDecomp, nWords );        // Simulate the decomposed network

    for ( f = 0; f < Gia_ManRegNum(pDecomp); f++ )
    {
        int iCi = Gia_ManPiNum(pDecomp) + f;        // Get the CI index of the flip-flop in the decomposed network
        int fOrig = (vCiMap ? Vec_IntEntry( vCiMap, iCi ) : iCi) - Gia_ManPiNum(pOrig);      // Get the corresponding CI index in the original network
        int idOrig = Gia_ObjId( pOrig, Gia_ManRi( pOrig, fOrig ) );
        int idDecomp = Gia_ObjId( pDecomp, Gia_ManRi( pDecomp, f ) );

        if ( strcmp(Glr_FfName(pOrig, fOrig), Glr_FfName(pDecomp, f)) )
        {
            nBadName++;
            if ( fVerbose )
                Abc_Print( 1, "Register name mismatch: Original = %s, Decomposed = %s\n", Glr_FfName(pOrig, fOrig), Glr_FfName(pDecomp, f) );
        }
    

        for ( w = 0; w < nWords; w++ )
            if ( Vec_WrdEntry(vSimOrig, idOrig * nWords + w) != Vec_WrdEntry(vSimDecomp, idDecomp * nWords + w) )
                break;
        
        if ( w < nWords )
        {
            nBadFunc++;
            if ( fVerbose )
                Abc_Print( 1, "Register function mismatch: Original = %s, Decomposed = %s\n", Glr_FfName(pOrig, fOrig), Glr_FfName(pDecomp, f)  );
        }
    }

    Vec_WrdFree( vCiOrig );
    Vec_WrdFree( vCiDecomp );
    Vec_WrdFree( vSimOrig );
    Vec_WrdFree( vSimDecomp );

    return (nBadName + nBadFunc);
}


/**Function*************************************************************

  Synopsis    [Extract a PO from a multi-property design]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Glr_ManDupOnePONamed( Gia_Man_t * p, int iPo, Gia_Man_t * pOrig )      // p is the multi-property design, pOrig is the original undecomposed input design
{
    Gia_Man_t *pOne, *pCone;
    Gia_Obj_t *pObj;
    int i, nCommons = 0;    

    // &gla's splitter, all CI's are retained and only redundant ANDs are removed
    pOne = Gia_ManDupDfsOnePo( p, iPo );
    assert( Gia_ManCiNum(pOne) == Gia_ManCiNum(p) );

    // Since all CIs are retained, we can copy the names of the CIs from the original network to the new network
    if ( p->vNamesIn )
        pOne->vNamesIn = Vec_PtrDupStr( p->vNamesIn );

    pCone = Gia_ManSeqCleanup( pOne );

    // Initialize the abstraction for the sub-property if the original network has abstraction information
    if ( pOrig->vGateClasses )
    {
        // To ensure both have the same number of CIs and registers, as we are going to compare the next state functions of the flip-flops in both networks
        // After fold, the number of flip-flops can be more
        assert( Gia_ManPiNum(pOrig) == Gia_ManPiNum(pOne) && Gia_ManRegNum(pOrig) <= Gia_ManRegNum(pOne) );
        pCone->vGateClasses = Vec_IntStart( Gia_ManObjNum(pCone) );
        Vec_IntWriteEntry( pCone->vGateClasses, 0, 1 );
        Vec_IntWriteEntry( pCone->vGateClasses, Gia_ObjFaninId0p(pCone, Gia_ManPo(pCone, 0)), 1 );
    }

    if ( pOne->vNamesIn )
    {
        pCone->vNamesIn = Vec_PtrAlloc( Gia_ManCiNum(pCone) );      // Allocate memory for the names of the CIs in the new network
        Gia_ManForEachCi( pOne, pObj, i )  
        {
            if ( !~pObj->Value )
                continue;               // Skip objects which are not included in the COI
            
            if ( pCone->vNamesIn )
                Vec_PtrPush( pCone->vNamesIn, Abc_UtilStrsav( (char *)Vec_PtrEntry(pOne->vNamesIn, i) ) );  // Copy the name of the CI from the original network to the new network
            
            if ( pCone->vGateClasses && i < Gia_ManCiNum(pOrig) && Gia_ObjIsRo(pOne, pObj) && Vec_IntEntry(pOrig->vGateClasses, Gia_ObjId(pOrig, Gia_ManCi(pOrig, i))) )
            {
                Vec_IntWriteEntry( pCone->vGateClasses, Abc_Lit2Var(pObj->Value), 1 );
                Abc_Print( 1, "Flop %s is common to the original and decomposed networks\n", (char *)Vec_PtrEntry(pOne->vNamesIn, i) );
                nCommons++;
            }
        }
        assert( Vec_PtrSize(pCone->vNamesIn) == Gia_ManCiNum(pCone) );
    }
    Gia_ManStop( pOne );
    return pCone;
}



/**Function*************************************************************

  Synopsis    [To share the flops from the abstract model among the original and decomposed properties]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Vec_Ptr_t * Glr_ManGetAbsFlopNames( Gia_Man_t * p )
{
    Vec_Ptr_t * vFlopNames = Vec_PtrAlloc( 100 );
    Gia_Obj_t * pObj;
    int i;

    if ( p->vGateClasses == NULL )
        return vFlopNames;

    Gia_ManForEachRo( p, pObj, i )
    {
        if ( Vec_IntEntry( p->vGateClasses, Gia_ObjId(p, pObj) ) )
        {
            char * pName = Gia_ObjCiName( p, Gia_ObjCioId(pObj) );
            if ( pName && !strncmp(pName, "GLR_FOLD_", 9) )
                continue; // Skip the flops that were added during folding
            Vec_PtrPush( vFlopNames, Abc_UtilStrsav( Gia_ObjCiName(p, Gia_ObjCioId(pObj)) ) );
            Abc_Print( 1, "Saving flop %d (%s)\n", Gia_ObjCioId(pObj), (char *)Vec_PtrEntry(p->vNamesIn, Gia_ObjCioId(pObj)) );
        }
    }
    return vFlopNames;
}





/**Function*************************************************************

  Synopsis    [To restart retaining the last state of abstraction (retaining the solver state)]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Ga2_ManDetatchState( Ga2_Man_t * p, int iFrameStall )
{
    Ga2_Saved_t * pState = ABC_ALLOC( Ga2_Saved_t, 1 );
    Gia_Obj_t * pObj;
    int i, f, Lit;

    assert( p->pGia->vGateClasses != NULL );

    // include the stalled frame as well, its base clauses survived the rollback
    pState->nFrames = Abc_MinInt( iFrameStall + 1, Vec_PtrSize(p->vId2Lit) );  // To save the number of frames that have been proved so far
    pState->nSatVars = p->nSatVars;
    pState->pSat = p->pSat;
    pState->vFlopNames = Vec_PtrAlloc( 100 );
    pState->vTriples = Vec_IntAlloc( 100 );

    // we store the gates as well as the flops 
    pState->vAbsIds = Vec_IntAlloc( Vec_IntSize(p->vAbs) );
    Gia_ManForEachObjVec( p->vAbs, p->pGia, pObj, i )
        if ( i > 0 )                                                // skipping the const0
            Vec_IntPush( pState->vAbsIds, Gia_ObjId(p->pGia, pObj) );

    Gia_ManForEachObjVec( p->vValues, p->pGia, pObj, i )            // i = aid
    {
        if ( i == 0 ) continue;                                     // skipping the const0
        if ( Gia_ObjIsRo(p->pGia, pObj) && Ga2_ObjIsAbs(p, pObj) )  // adding only the abstracted (not ppi) flops
        {
            Vec_PtrPush( pState->vFlopNames, Abc_UtilStrsav( Gia_ObjCiName(p->pGia, Gia_ObjCioId(pObj)) ) );
            Abc_Print( 1, "Saving state for flop %d (%s)\n", Gia_ObjCioId(pObj), (char *)Vec_PtrEntry(p->pGia->vNamesIn, Gia_ObjCioId(pObj)) );
        }

        // save literals for ALL objects (gates, flip-flops, ppis), keyed by GIA ID       
        for ( f = 0; f < pState->nFrames; f++ )                     // For each GIA object included in the abstraction, save the corresponding literal for each frame
        {  
            Vec_Int_t * vMap = Ga2_MapFrameMap( p, f );             // To get vId2Lit[f] in vMap
            Lit = i < Vec_IntSize(vMap) ? Vec_IntEntry( vMap, i ) : -1;
            if ( Lit >= 0 )
                Vec_IntPushThree( pState->vTriples, Gia_ObjId(p->pGia, pObj), f, Lit );
        }
    }

    Abc_Print( 1, "SAVED: Vars:%d, Clauses:%d, Learnts=%d, Frames=%d, triples=%d\n", pState->nSatVars, sat_solver2_nclauses(pState->pSat), sat_solver2_nlearnts(pState->pSat), pState->nFrames, Vec_IntSize(pState->vTriples)/3 );

    Ga2_SavedState = pState;                                        // To save the state of the abstraction, including the solver state, flop names, and flop literals for each frame
    p->pSat = NULL;                                                 // Detach the solver from the current abstraction manager, so that it can be reused in the next abstraction manager
    
    // Drop the abstract model stored, while resuming we will manually restore the flops by name
    // Vec_IntFreeP( &p->pGia->vGateClasses );

    Abc_Print( 1, "Saved state for %d flops and %d frames.\n", Vec_PtrSize(pState->vFlopNames), pState->nFrames );
}

// helper: find RO by name in current GIA (-1 if absent)
static int Glr_FindRoByName( Gia_Man_t * p, char * pName )
{
    Gia_Obj_t * pObj; int i;
    Gia_ManForEachRo( p, pObj, i )
        if ( !strcmp( Gia_ObjCiName(p, Gia_ObjCioId(pObj)), pName ) )   // Checks the name of the flip-flop stored in vNamesIn of the GIA manager
            return Gia_ObjId( p, pObj );
    return -1;
}


static int Glr_ForwardFlops( Gia_Man_t * p, Vec_Ptr_t * vFlopNames )
{
    char * pName;
    int i, iRo, nAdded = 0;

    assert( p->vGateClasses != NULL );

    Vec_PtrForEachEntry( char *, vFlopNames, pName, i )
    {
        iRo = Glr_FindRoByName( p, pName );
        if ( iRo < 0 )
            Abc_Print( 1, "Flop %s not found in current GIA\n", pName );
        else
        {
            if ( Vec_IntEntry( p->vGateClasses, iRo ) )
            {
                nAdded++;
                continue; // already added
            }
            Vec_IntWriteEntry( p->vGateClasses, iRo, 1 );   // Mark the flop as added to the abstraction
            nAdded++;
        }
    }
    return nAdded;
}

static int Glr_ManForwardToParent( Gia_Man_t * p, Gia_Man_t * pCone, int fVerbose )
{
    Vec_Ptr_t * vFlopNames = Glr_ManGetAbsFlopNames( pCone );           // To get the names of the flops in the decomposed network that are part of the abstraction
    char * pName;
    int i, nFwd = 0;

    // If we have a saved state, then we need to add these flops to the list of saved flops and not to vGateClasses, as we wipe it out between resuming and reloading
    if ( Ga2_SavedState )
    {
        Vec_PtrForEachEntry( char *, vFlopNames, pName, i )
        {
            if ( Vec_PtrFindStr( Ga2_SavedState->vFlopNames, pName ) >= 0 )
                continue; // already added
            Vec_PtrPush( Ga2_SavedState->vFlopNames, Abc_UtilStrsav( pName ) );
            if ( fVerbose )
                Abc_Print( 1, "Forwarding flop %s to parent abstraction\n", pName );
            nFwd++;
        }
        if ( fVerbose )
            Abc_Print( 1, "Forwarded %d flops to parent abstraction\n", nFwd );
    }
    // otherwise we add it to p's vGateClasses
    else        
    {
        if ( p->vGateClasses == NULL )
        {
            p->vGateClasses = Vec_IntStart( Gia_ManObjNum(p) );
            Vec_IntWriteEntry( p->vGateClasses, 0, 1 );
            Vec_IntWriteEntry( p->vGateClasses, Gia_ObjFaninId0p(p, Gia_ManPo(p, 0)), 1 );
        }

        nFwd = Glr_ForwardFlops( p, vFlopNames );
        if ( fVerbose )
            Abc_Print( 1, "Forwarded %d flops to parent abstraction\n", nFwd );
    }
    Vec_PtrFreeFree( vFlopNames );
    return nFwd;
}


// print literal of abstraction object iAid in every frame ("." = no SAT var yet)
static void Ga2_ManDumpLits( Ga2_Man_t * p, int iAid )
{
    int f, Lit;
    printf( " lits:" );
    for ( f = 0; f < Vec_PtrSize(p->vId2Lit); f++ )
    {
        Vec_Int_t * vMap = (Vec_Int_t *)Vec_PtrEntry( p->vId2Lit, f );
        Lit = iAid < Vec_IntSize(vMap) ? Vec_IntEntry( vMap, iAid ) : -1;
        if ( Lit < 0 ) printf( " ." ); else printf( " %d", Lit );
    }
    printf( "\n" );
}

void Ga2_ManDumpAids( Ga2_Man_t * p, char * pTag )
{
    Gia_Obj_t * pObj; int i;
    Gia_ManForEachObjVec( p->vValues, p->pGia, pObj, i )
    {
        printf( "AID run=%d rst=%d %-6s aid=%-5d name=%-5s gia=%-6d %-3s %-4s", Ga2_DumpRun, Ga2_DumpRst, pTag, i,
            p->pGia->vNamesIn && Gia_ObjIsRo(p->pGia,pObj) ? (char *)Vec_PtrEntry(p->pGia->vNamesIn, Gia_ObjCioId(pObj)) : "NULL",
            Gia_ObjId(p->pGia, pObj),
            Gia_ObjIsRo(p->pGia,pObj) ? "RO" : Gia_ObjIsPi(p->pGia,pObj) ? "PI" : Gia_ObjIsAnd(pObj) ? "AND" : "C0",
            Ga2_ObjIsAbs0(p,pObj) ? "abs0" : Ga2_ObjIsAbs(p,pObj) ? "abs" : "ppi" );
        Ga2_ManDumpLits( p, i );
    }
}




int Ga2_ManRestartReuse( Ga2_Man_t * p )
{
    if ( p->pSat ) Ga2_ManDumpAids( p, "start" );   // state just before this restart
    Ga2_Saved_t * pState = Ga2_SavedState;
    Vec_Int_t * vToAdd;
    int Lit = 1, i, f, iObj, k;
    assert( p->pGia != NULL && p->pGia->vGateClasses != NULL );
    assert( Gia_ManPi(p->pGia, 0)->fPhase ); // marks are set
    if ( p->pSat )
        return 1;

    if ( pState )                   // reuse the solver from the previous abstraction, if one exists
    {
        p->pSat = pState->pSat;
        pState->pSat = NULL;
        Vec_IntFreeP( &p->pGia->vGateClasses );
        // Rebuilding the abstraction for the current GIA, since the previous abstraction was dropped when the solver was detached
        p->pGia->vGateClasses = Vec_IntStart( Gia_ManObjNum(p->pGia) );
        Vec_IntWriteEntry( p->pGia->vGateClasses, 0, 1 );
        Vec_IntWriteEntry( p->pGia->vGateClasses, Gia_ObjFaninId0p(p->pGia, Gia_ManPo(p->pGia, 0)), 1 );

        Vec_IntFreeP( &Glr_vEncoded );
        Glr_vEncoded = Vec_IntStart( Gia_ManObjNum(p->pGia) );
        Vec_IntForEachEntry( pState->vAbsIds, iObj, k )
        {
            Vec_IntWriteEntry( Glr_vEncoded, iObj, 1 );
            if ( Vec_IntEntry( p->pGia->vGateClasses, iObj ) )
                continue; // already added
            Vec_IntWriteEntry( p->pGia->vGateClasses, iObj, 1 );
            Abc_Print( 1, "Forwarding GIA ID %d to current abstraction\n", iObj );
        }
        Glr_nFramesEnc = pState->nFrames;

        // To add the flops based on name to the abstraction
        int nFwd = Glr_ForwardFlops( p->pGia, pState->vFlopNames );
        Abc_Print( 1, "Forwarded %d flip-flops.\n", nFwd );
    }
    else                            // otherwise delete the previous solver and create a new one
    {
        // clear SAT variable numbers (begin with 1)
        if ( p->pSat ) sat_solver2_delete( p->pSat );
        p->pSat      = sat_solver2_new();
        p->pSat->nLearntStart = p->pPars->nLearnedStart;
        p->pSat->nLearntDelta = p->pPars->nLearnedDelta;
        p->pSat->nLearntRatio = p->pPars->nLearnedPerce;
        p->pSat->nLearntMax   = p->pSat->nLearntStart;
        // add clause x0 = 0  (lit0 = 1; lit1 = 0)
        sat_solver2_addclause( p->pSat, &Lit, &Lit + 1, -1 );
        // remove previous abstraction
        Ga2_ManShrinkAbs( p, 1, 1, 1 );
    }


    // start new abstraction
    vToAdd = Ga2_ManAbsDerive( p->pGia );
    assert( p->pSat->pPrf2 == NULL );
    assert( p->pPars->iFrame < 0 );
    Ga2_ManAddToAbs( p, vToAdd );
    Vec_IntFree( vToAdd );
    p->LimAbs = Vec_IntSize(p->vAbs);
    p->LimPpi = Vec_IntSize(p->vValues);

    if ( pState )
    {
        int nSeeded = 0, iGia, aid;
        p->nSatVars = pState->nSatVars;             // new variables start after the old ones  
        // p->LimAbs = p->LimPpi = 1;                  // all objects are static, hence not assigned new literal id and reads pre-assigned literal id               
        
        // to create the frame map for each frame, and pre-fill the saved literals for each object in the abstraction
        for ( f = 0; f < pState->nFrames; f++ )
        {
            // p->vId2Lit exists, because of ManStart() function, which allocates it memory
            if ( f == Vec_PtrSize(p->vId2Lit) )     // if 0..(f-1) frames exist, but not f, then create a new frame map for f
                Vec_PtrPush( p->vId2Lit, Vec_IntAlloc(0) );
            Vec_IntFillExtra( Ga2_MapFrameMap(p, f), Vec_IntSize(p->vValues), -1 );     // To grow the frame map for f to the size of vValues, and fill the new entries with -1
        }
        
        for ( i = 0; i+2 < Vec_IntSize(pState->vTriples); i += 3 )
        {
            iGia = Vec_IntEntry( pState->vTriples, i );
            f    = Vec_IntEntry( pState->vTriples, i + 1 );
            Lit  = Vec_IntEntry( pState->vTriples, i + 2 );
            aid  = Ga2_ObjId( p, Gia_ManObj(p->pGia, iGia) );
            if ( aid < 0 ) continue;                                // Object not found in abstraction
            assert( Abc_Lit2Var(Lit) < p->nSatVars );
            Vec_IntWriteEntry( Ga2_MapFrameMap(p, f), aid, Lit );   // pre-fill the saved literal for the object in the frame map
            nSeeded++;
        }

        Abc_Print( 1, "RESUME: Vars:%d, Clauses:%d, SatVars=%d, Learnts=%d, Frames=%d, triples=%d, seeded=%d\n", sat_solver2_nvars(p->pSat), sat_solver2_nclauses(p->pSat), p->nSatVars, sat_solver2_nlearnts(p->pSat), pState->nFrames, Vec_IntSize(pState->vTriples)/3, nSeeded );
        
        if ( Ga2_SavedState )
        {
            if ( Ga2_SavedState->pSat )
                sat_solver2_delete( Ga2_SavedState->pSat );
            Vec_IntFree( pState->vTriples ); 
            Vec_IntFree( pState->vAbsIds );
            Vec_PtrFreeFree( pState->vFlopNames );
            ABC_FREE( pState );
            Ga2_SavedState = NULL;
        }
    }
    // set runtime limit
    if ( p->pPars->nTimeOut )
        sat_solver2_set_runtime_limit( p->pSat, p->pPars->nTimeOut * CLOCKS_PER_SEC + p->timeStart );
    // clean the hash table
    memset( p->pTable, 0, 6 * sizeof(int) * p->nTable );
    if ( p->pSat ) Ga2_ManDumpAids( p, "end" );   // state just before this restart
    return 0;
}

void Ga2_ManAddAbsClausesReuse( Ga2_Man_t * p, int f )
{
    Gia_Obj_t * pObj;
    int i;

    if ( Glr_vEncoded == NULL || f >= Glr_nFramesEnc )
    {
        Ga2_ManAddAbsClauses( p, f );
        return;
    }

    if ( Vec_IntEntry( Ga2_MapFrameMap(p, f), 0 ) == -1 )
        Vec_IntWriteEntry( Ga2_MapFrameMap(p, f), 0, 0 );
    Gia_ManForEachObjVec( p->vAbs, p->pGia, pObj, i )
        if ( i > 0 && !Vec_IntEntry( Glr_vEncoded, Gia_ObjId(p->pGia, pObj) ) )
            Ga2_ManAddToAbsOneStatic( p, pObj, f, 1 );
}

/**Function*************************************************************

  Synopsis    [Performs gate-level abstraction with abstraction reuse]

  Description [Returns 0 when SAT, 1 when UNSAT, -1 when undecided]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Gia_ManPerformGlaReuse( Gia_Man_t * pAig, Abs_Par_t * pPars )
{
    // // SAUMYA: Use frame count to determine when to terminate
    // int nFrameNew = 15;                         // Number of new frames solved
    // int nFrameStart = pPars->iFrameProved;      // Starting frame count

    // Abc_Print( 1, "Start frame: %d, New frames to solve: %d\n", nFrameStart, nFrameNew );
    int nConfsPrev = 0;                           // Number of conflicts in the previous iteration
    int fUseSecondCore = 1;
    Ga2_Man_t * p;
    Vec_Int_t * vCore, * vPPis;
    abctime clk2, clk = Abc_Clock();
    int Status = l_Undef, RetValue = -1, iFrameTryToProve = -1, fOneIsSent = 0, fSavedState = 0, iFrameStall = -1; //, iFrameRestart = -1;
    int  iFrameEntry = pPars->iFrameProved;
    int i, c, f, Lit;
    pPars->iFrame = -1;
    // check trivial case 
    assert( Gia_ManPoNum(pAig) == 1 ); 
    ABC_FREE( pAig->pCexSeq );
    if ( Gia_ObjIsConst0(Gia_ObjFanin0(Gia_ManPo(pAig,0))) )
    {
        if ( !Gia_ObjFaninC0(Gia_ManPo(pAig,0)) )
        {
            Abc_Print( 1, "Sequential miter is trivially UNSAT.\n" );
            return 1;
        }
        pAig->pCexSeq = Abc_CexMakeTriv( Gia_ManRegNum(pAig), Gia_ManPiNum(pAig), 1, 0 );
        Abc_Print( 1, "Sequential miter is trivially SAT.\n" );
        return 0;
    }
    // create gate classes if not given
    if ( pAig->vGateClasses == NULL )
    {
        pAig->vGateClasses = Vec_IntStart( Gia_ManObjNum(pAig) );
        Vec_IntWriteEntry( pAig->vGateClasses, 0, 1 );
        Vec_IntWriteEntry( pAig->vGateClasses, Gia_ObjFaninId0p(pAig, Gia_ManPo(pAig, 0)), 1 );
    }
    // start the manager
    p = Ga2_ManStart( pAig, pPars );
    p->timeInit = Abc_Clock() - clk;
    // perform initial abstraction
    if ( p->pPars->fVerbose )
    {
        Abc_Print( 1, "Running gate-level abstraction (GLA) with the following parameters:\n" );
        Abc_Print( 1, "FrameMax = %d  ConfMax = %d  Timeout = %d  Limit = %d %%  Limit2 = %d %%  RatioMax = %d %%\n", 
            pPars->nFramesMax, pPars->nConfLimit, pPars->nTimeOut, pPars->nRatioMin, pPars->nRatioMin2, pPars->nRatioMax );
        Abc_Print( 1, "LrnStart = %d  LrnDelta = %d  LrnRatio = %d %%  Skip = %d  SimpleCNF = %d  Dump = %d\n", 
            pPars->nLearnedStart, pPars->nLearnedDelta, pPars->nLearnedPerce, pPars->fUseSkip, pPars->fUseSimple, pPars->fDumpVabs|pPars->fDumpMabs );
        if ( pPars->fDumpVabs || pPars->fDumpMabs )
            Abc_Print( 1, "%s will be continuously dumped into file \"%s\".\n", 
                pPars->fDumpVabs ? "Abstracted model" : "Miter with abstraction map",
                Ga2_GlaGetFileName(p, pPars->fDumpVabs) );
        if ( pPars->fDumpMabs )
        {
            {
                char Command[1000];
                Abc_FrameSetStatus( -1 );
                Abc_FrameSetCex( NULL );
                Abc_FrameSetNFrames( -1 );
                sprintf( Command, "write_status %s", Extra_FileNameGenericAppend((char *)(p->pPars->pFileVabs ? p->pPars->pFileVabs : "glabs.aig"), ".status"));
                Cmd_CommandExecute( Abc_FrameGetGlobalFrame(), Command );
            }
            {
                // create trivial abstraction map
                Gia_Obj_t * pObj; 
                char * pFileName = Ga2_GlaGetFileName(p, 0);
                Vec_Int_t * vMap = pAig->vGateClasses; pAig->vGateClasses = NULL;
                pAig->vGateClasses = Vec_IntStart( Gia_ManObjNum(pAig) );
                Vec_IntWriteEntry( pAig->vGateClasses, 0, 1 );
                Gia_ManForEachAnd( pAig, pObj, i )
                    Vec_IntWriteEntry( pAig->vGateClasses, i, 1 );
                Gia_ManForEachRo( pAig, pObj, i )
                    Vec_IntWriteEntry( pAig->vGateClasses, Gia_ObjId(pAig, pObj), 1 );
                Gia_AigerWrite( pAig, pFileName, 0, 0, 0 );
                Vec_IntFree( pAig->vGateClasses );
                pAig->vGateClasses = vMap;
                if ( p->pPars->fVerbose )
                    Abc_Print( 1, "Dumping miter with abstraction map into file \"%s\"...\n", pFileName );
            }
        }
        Abc_Print( 1, " Frame   %%   Abs  PPI   FF   LUT   Confl  Cex   Vars   Clas   Lrns     Time        Mem\n" );
    }
    // iterate unrolling
    for ( i = f = 0; !pPars->nFramesMax || f < pPars->nFramesMax; i++ )
    {
        int nAbsOld;
        if ( pPars->pFuncStop && pPars->pFuncStop(pPars->RunId) )
            goto finish;       
        // remember the timeframe
        p->pPars->iFrame = -1;
        // create new SAT solver
        // Ga2_ManRestart( p );

        
        // SAUMYA: To measure the number of conflicts in the previous iteration, to be used for enforcing the conflict limit strongly in the current iteration
        if ( p->pSat )
            nConfsPrev += sat_solver2_nconflicts(p->pSat);


        // SAUMYA: To resume from saved state, if it exists, otherwise restart normally (this check is only for original property, not for the decompositions)
        if ( i == 0 && Ga2_SavedState && pPars->fIsOrigPO )
            Ga2_ManRestartReuse( p ); 
        else
        {
            Vec_IntFreeP( &Glr_vEncoded );
            Glr_nFramesEnc = 0;
            Ga2_ManRestart( p );
        }


        // remember abstraction size after the last restart
        nAbsOld = Vec_IntSize(p->vAbs);
        // unroll the circuit
        for ( f = 0; !pPars->nFramesMax || f < pPars->nFramesMax; f++ )
        {
            abctime clkFrame = Abc_Clock();                         // SAUMYA: To measure the time taken for each frame
            int fNewFrame = ( f > p->pPars->iFrameProved );         // SAUMYA: To maintain time only when the frame is actually proved, and not when they are just unrolled during restarts
            // int FrameBudget = ( fNewFrame && pPars->fFrameBudget && !(pPars->fIsOrigPO && f <= (iFrameEntry + 1)) ) ? Glr_GetTimeBudget( Glr_iCurrProp ) : -1;  // SAUMYA: To enforce the conflict limit strongly in the current flow, we fix the number of allowed conflicts in the solver itself
            int ConfBudget = ( i >= 2 && fNewFrame && pPars->fConfBudget && !(pPars->fIsOrigPO && f <= (iFrameEntry + 1)) ) ? Glr_GetConfBudget( Glr_iCurrProp ) : -1;  // SAUMYA: To enforce the conflict limit strongly in the current flow, we fix the number of allowed conflicts in the solver itself
            
            // int MedianTime = ( fNewFrame && pPars->fFrameBudget ) ? Glr_GetFrameTimeMedian( Glr_iCurrProp ) : -1; // SAUMYA: To get the median time for the current frame
            // int MedianConf = ( fNewFrame && pPars->fConfBudget ) ? Glr_GetFrameConfMedian( Glr_iCurrProp ) : -1;  // SAUMYA: To get the median conflicts for the current frame
            
            // if ( pPars->fIsOrigPO )
            //     Abc_Print( 1, "\t[dbg] f=%d new=%d frameBudgetFlag=%d entry=%d budget=%d ms\n",
            //         f, fNewFrame, pPars->fFrameBudget, iFrameEntry, FrameBudget );

            if ( pPars->fIsOrigPO )
                Abc_Print( 1, "\t[dbg] f=%d new=%d confBudgetFlag=%d entry=%d budget=%d confs\n",
                    f, fNewFrame, pPars->fConfBudget, iFrameEntry, ConfBudget );

            if ( pPars->pFuncStop && pPars->pFuncStop(pPars->RunId) )
                goto finish;
            // remember current limits
            int nConflsBeg = sat_solver2_nconflicts(p->pSat);
            int nAbs       = Vec_IntSize(p->vAbs);
            int nValues    = Vec_IntSize(p->vValues);
            int nVarsOld;                                           // To store the number of SAT variables before solving for the current frame
            // remember the timeframe
            p->pPars->iFrame = f;
            // extend and clear storage
            if ( f == Vec_PtrSize(p->vId2Lit) )
                Vec_PtrPush( p->vId2Lit, Vec_IntAlloc(0) );
            Vec_IntFillExtra( Ga2_MapFrameMap(p, f), Vec_IntSize(p->vValues), -1 );
            // add static clauses to this timeframe
            Ga2_ManAddAbsClausesReuse( p, f );
            // skip checking if skipcheck is enabled (&gla -s)
            if ( p->pPars->fUseSkip && f <= p->pPars->iFrameProved )
                continue;
            // skip checking if we need to skip several starting frames (&gla -S <num>)
            if ( p->pPars->nFramesStart && f <= p->pPars->nFramesStart )
                continue;
            // get the output literal
            // Lit = Ga2_ManUnroll_rec( p, Gia_ManPo(pAig,0), f );
            Lit = Ga2_ObjFindLit( p, Gia_ObjFanin0(Gia_ManPo(pAig,0)), f );
            assert( Lit >= 0 );
            Lit = Abc_LitNotCond( Lit, Gia_ObjFaninC0(Gia_ManPo(pAig,0)) );
            if ( Lit == 0 )
                continue;
            assert( Lit > 1 );
            // check for counter-examples
            if ( p->nSatVars > sat_solver2_nvars(p->pSat) )
                sat_solver2_setnvars( p->pSat, p->nSatVars );
            nVarsOld = p->nSatVars;
            for ( c = 0; ; c++ )
            {
                if ( pPars->pFuncStop && pPars->pFuncStop(pPars->RunId) )
                {
                    Status = l_Undef;
                    goto finish;
                }
                // consider the special case when the target literal is implied false
                // by implications which happened as a result of previous refinements
                // note that incremental UNSAT core cannot be computed because there is no learned clauses
                // in this case, we will assume that UNSAT core cannot reduce the problem
                if ( var_is_assigned(p->pSat, Abc_Lit2Var(Lit)) )
                {
                    Prf_ManStopP( &p->pSat->pPrf2 );
                    break;
                }
                // perform SAT solving
                // SAUMYA: To enforce the conflict limit strongly in the current flow, we fix the number of allowed conflicts in the solver itself
                int nConfCall = pPars->nConfLimit, fBudgetCall = 0;
                if ( fNewFrame && pPars->fConfBudget && ConfBudget > 0 )
                {
                    int nLeft = Abc_MaxInt( 1, ConfBudget - (sat_solver2_nconflicts(p->pSat)-nConflsBeg) );
                    if ( nConfCall == 0 || nLeft < nConfCall )
                    {
                        nConfCall = nLeft;
                        fBudgetCall = 1;
                    }
                }
                clk2 = Abc_Clock();
                Status = sat_solver2_solve( p->pSat, &Lit, &Lit+1, (ABC_INT64_T)nConfCall, (ABC_INT64_T)0, (ABC_INT64_T)0, (ABC_INT64_T)0 );
                // SAUMYA: cap this solve at the frame's time budget
                // abctime nLimitOld = 0; 
                // int fBudgetCall = 0;
                // if ( FrameBudget > 0 )
                // {
                //     abctime clkCap = clkFrame + (abctime)FrameBudget * CLOCKS_PER_SEC / 1000;       // To get the budget in s from ms
                //     if ( !p->pSat->nRuntimeLimit || clkCap < p->pSat->nRuntimeLimit )               // it sets the limit to new value, then returns the old value to the caller
                //         nLimitOld = sat_solver2_set_runtime_limit( p->pSat, clkCap ), fBudgetCall = 1;      
                // }
                // clk2 = Abc_Clock();
                // Status = sat_solver2_solve( p->pSat, &Lit, &Lit+1, (ABC_INT64_T)pPars->nConfLimit, (ABC_INT64_T)0, (ABC_INT64_T)0, (ABC_INT64_T)0 );
                // if ( fBudgetCall )
                //     sat_solver2_set_runtime_limit( p->pSat, nLimitOld );          // restore the global timeout
                // clk2 = Abc_Clock();
                // Status = sat_solver2_solve( p->pSat, &Lit, &Lit+1, (ABC_INT64_T)pPars->nConfLimit, (ABC_INT64_T)0, (ABC_INT64_T)0, (ABC_INT64_T)0 );
                if ( Status == l_True ) // perform refinement
                {
                    p->nCexes++;
                    p->timeSat += Abc_Clock() - clk2;

                    // cancel old one if it was sent
                    if ( Abc_FrameIsBridgeMode() && fOneIsSent )
                    {
                        Gia_Ga2SendCancel( p, pPars->fVerbose );
                        fOneIsSent = 0;
                    }
                    if ( iFrameTryToProve >= 0 )
                    {
                        Gia_GlaProveCancel( pPars->fVerbose );
                        iFrameTryToProve = -1;
                    }

                    // perform refinement
                    clk2 = Abc_Clock();
                    Rnm_ManSetRefId( p->pRnm, c );
                    vPPis = Ga2_ManRefine( p );
                    p->timeCex += Abc_Clock() - clk2;
                    if ( vPPis == NULL )
                    {
                        if ( pPars->fVerbose )
                            Ga2_ManAbsPrintFrame( p, f, sat_solver2_nconflicts(p->pSat)-nConflsBeg, c, Abc_Clock() - clk, 1 );
                        goto finish;
                    }
                    
                    // SAUMYA: Stall detection
                    if ( fNewFrame )
                    {
                        // if ( pPars->fFrameBudget && FrameBudget >= 0 && (int)( (Abc_Clock() - clkFrame) * 1000 / CLOCKS_PER_SEC ) > FrameBudget )
                        // {
                        //     Abc_Print( 1, "Stall in frame %d (prop %d), Total time spent till now: %.2fs. Time spent on current frame is %.2fs (Budget is %dms). Rolling back to the last UNSAT core\n", f, Glr_iCurrProp, 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC, 1.0 * (Abc_Clock() - clkFrame) / CLOCKS_PER_SEC, FrameBudget );
                        //     Glr_OrigBoostNoteStall( f );
                        //     if ( c > 0 )
                        //     {
                        //         Prf_ManStopP( &p->pSat->pPrf2 );
                        //         sat_solver2_rollback( p->pSat );
                        //         Ga2_ManShrinkAbs( p, nAbs, nValues, nVarsOld );
                        //     }
                        //     p->nObjAdded -= Vec_IntSize(vPPis);
                        //     Vec_IntFree( vPPis );
                        //     iFrameStall = f;
                        //     Status = l_Undef;
                        //     if ( pPars->fIsOrigPO ) fSavedState = 1;  // To save the state of the abstraction manager, so that we can resume from it later
                        //     goto finish;
                        // }
                        if ( pPars->fConfBudget && ConfBudget > 0 && (sat_solver2_nconflicts(p->pSat)-nConflsBeg) > ConfBudget )
                        {
                            Abc_Print( 1, "Stall in frame %d (prop %d), conflicts in current frame: %d. Rolling back to the last UNSAT core\n", f, Glr_iCurrProp, sat_solver2_nconflicts(p->pSat)-nConflsBeg );
                            Glr_OrigBoostNoteStall( f );
                            if ( c > 0 )
                            {
                                Prf_ManStopP( &p->pSat->pPrf2 );
                                sat_solver2_rollback( p->pSat );
                                Ga2_ManShrinkAbs( p, nAbs, nValues, nVarsOld );
                            }
                            p->nObjAdded -= Vec_IntSize(vPPis);
                            Vec_IntFree( vPPis );
                            iFrameStall = f;
                            Status = l_Undef;
                            if ( pPars->fIsOrigPO ) fSavedState = 1;  // To save the state of the abstraction manager, so that we can resume from it later
                            goto finish;
                        }
                    }

                    if ( c == 0 )
                    {
                        // Ga2_ManRefinePrintPPis( p );
                        // create bookmark to be used for rollback
                        assert( nVarsOld == p->pSat->size );
                        sat_solver2_bookmark( p->pSat );
                        // start incremental proof manager
                        assert( p->pSat->pPrf2 == NULL );
                        p->pSat->pPrf2 = Prf_ManAlloc();
                        if ( p->pSat->pPrf2 )
                        {
                            p->nProofIds = 0;
                            Vec_IntFill( p->vProofIds, Gia_ManObjNum(p->pGia), -1 );
                            Prf_ManRestart( p->pSat->pPrf2, p->vProofIds, sat_solver2_nlearnts(p->pSat), Vec_IntSize(vPPis) );
                        }
                    }
                    else
                    {
                        // resize the proof logger
                        if ( p->pSat->pPrf2 )
                            Prf_ManGrow( p->pSat->pPrf2, p->nProofIds + Vec_IntSize(vPPis) );
                    }

                    Ga2_ManAddToAbs( p, vPPis );
                    Vec_IntFree( vPPis );
                    if ( pPars->fVerbose )
                        Ga2_ManAbsPrintFrame( p, f, sat_solver2_nconflicts(p->pSat)-nConflsBeg, c+1, Abc_Clock() - clk, 0 );
                    // check if the number of objects is below limit
                    if ( pPars->nRatioMin2 && Vec_IntSize(p->vAbs) >= p->nMarked * pPars->nRatioMin2 / 100 )
                    {
                        Status = l_Undef;
                        goto finish;
                    }
                    continue;
                }
                p->timeUnsat += Abc_Clock() - clk2;
                // SAUMYA: time budget exhausted -> stall
                if ( Status == l_Undef && fBudgetCall ) 
                {
                    // Abc_Print( 1, "Stall in frame %d (prop %d), Total time spent till now: %.2fs. Time spent on current frame is %.2fs (Budget is %dms). Rolling back to the last UNSAT core\n", f, Glr_iCurrProp, 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC, 1.0 * (Abc_Clock() - clkFrame) / CLOCKS_PER_SEC, FrameBudget );
                    Abc_Print( 1, "Stall in frame %d (prop %d), conflicts in current frame: %d (Budget = %d). Rolling back to the last UNSAT core\n", f, Glr_iCurrProp, sat_solver2_nconflicts(p->pSat)-nConflsBeg, ConfBudget );
                    Glr_OrigBoostNoteStall( f );
                    if ( c > 0 )
                    {
                        Prf_ManStopP( &p->pSat->pPrf2 );
                        sat_solver2_rollback( p->pSat );
                        Ga2_ManShrinkAbs( p, nAbs, nValues, nVarsOld );
                    }
                    iFrameStall = f;
                    if ( pPars->fIsOrigPO ) fSavedState = 1;  // To save the state of the abstraction manager, so that we can resume from it later  
                    goto finish;
                }
                if ( Status == l_Undef ) // ran out of resources
                    goto finish;
                if ( p->pSat->nRuntimeLimit && Abc_Clock() > p->pSat->nRuntimeLimit ) // timeout
                    goto finish;
                if ( c == 0 )
                {
                    if ( f > p->pPars->iFrameProved )
                        p->pPars->nFramesNoChange++;
                    break;
                }
                if ( f > p->pPars->iFrameProved )
                    p->pPars->nFramesNoChange = 0;

                // derive the core
                assert( p->pSat->pPrf2 != NULL );
                vCore = (Vec_Int_t *)Sat_ProofCore( p->pSat );
                Prf_ManStopP( &p->pSat->pPrf2 );
                // update the SAT solver
                sat_solver2_rollback( p->pSat );
                // reduce abstraction
                Ga2_ManShrinkAbs( p, nAbs, nValues, nVarsOld );

                // purify UNSAT core
                if ( fUseSecondCore )
                {
//                    int nOldCore = Vec_IntSize(vCore);
                    // reverse the order of objects in the core
//                    Vec_IntSort( vCore, 0 );
//                    Vec_IntPrint( vCore );
                    // create bookmark to be used for rollback
                    assert( nVarsOld == p->pSat->size );
                    sat_solver2_bookmark( p->pSat );
                    // start incremental proof manager
                    assert( p->pSat->pPrf2 == NULL );
                    p->pSat->pPrf2 = Prf_ManAlloc();
                    if ( p->pSat->pPrf2 )
                    {
                        p->nProofIds = 0;
                        Vec_IntFill( p->vProofIds, Gia_ManObjNum(p->pGia), -1 );
                        Prf_ManRestart( p->pSat->pPrf2, p->vProofIds, sat_solver2_nlearnts(p->pSat), Vec_IntSize(vCore) );

                        Ga2_ManAddToAbs( p, vCore );
                        Vec_IntFree( vCore );
                    }
                    // run SAT solver
                    clk2 = Abc_Clock();
                    Status = sat_solver2_solve( p->pSat, &Lit, &Lit+1, (ABC_INT64_T)pPars->nConfLimit, (ABC_INT64_T)0, (ABC_INT64_T)0, (ABC_INT64_T)0 );
                    if ( Status == l_Undef )
                        goto finish;
                    assert( Status == l_False );
                    p->timeUnsat += Abc_Clock() - clk2;

                    // derive the core
                    assert( p->pSat->pPrf2 != NULL );
                    vCore = (Vec_Int_t *)Sat_ProofCore( p->pSat );
                    Prf_ManStopP( &p->pSat->pPrf2 );
                    // update the SAT solver
                    sat_solver2_rollback( p->pSat );
                    // reduce abstraction
                    Ga2_ManShrinkAbs( p, nAbs, nValues, nVarsOld );
//                    printf( "\n%4d -> %4d\n", nOldCore, Vec_IntSize(vCore) );
                }

                Ga2_ManAddToAbs( p, vCore );
//                Ga2_ManRefinePrint( p, vCore );
                Vec_IntFree( vCore );
                break;
            }
            // remember the last proved frame
            if ( p->pPars->iFrameProved < f )
                p->pPars->iFrameProved = f;
            
            if ( Glr_iCurrProp == 0 && f == Glr_iOrigStallFrame )
                Glr_nOrigBoost = 0; // Reset the boost count for the original property, since we have already stalled on it

            // SAUMYA: To push the frame time into the list
            if ( fNewFrame )
            {
                if ( pPars->fFrameBudget )
                {
                    if ( Glr_vFrameTime == NULL ) Glr_vFrameTime = Vec_VecAlloc( 100 );
                    abctime dt = Abc_Clock() - clkFrame;
                    Abc_Print( 1, "\tFrame %d took %ld ms\n", f, (long)(dt * 1000.0 / CLOCKS_PER_SEC) );

                    Vec_VecPushInt( Glr_vFrameTime, Glr_iCurrProp, (int)(1000.0 * dt / CLOCKS_PER_SEC) );
                }
                if ( pPars->fConfBudget )
                {
                    if ( Glr_vFrameConf == NULL ) Glr_vFrameConf = Vec_VecAlloc( 100 );
                    int nConf = sat_solver2_nconflicts(p->pSat)-nConflsBeg;
                    Abc_Print( 1, "\tFrame %d took %d conflicts\n", f, nConf );

                    Vec_VecPushInt( Glr_vFrameConf, Glr_iCurrProp, nConf );
                }
            }

            // print statistics
            if ( pPars->fVerbose )
                Ga2_ManAbsPrintFrame( p, f, sat_solver2_nconflicts(p->pSat)-nConflsBeg, c, Abc_Clock() - clk, 1 );
            // check if abstraction was proved
            if ( Gia_GlaProveCheck( pPars->fVerbose ) )
            {
                RetValue = 1;
                goto finish;
            }
            if ( c > 0 ) 
            {
                if ( p->pPars->fVeryVerbose )
                    Abc_Print( 1, "\n" );
                // recompute the abstraction
                Vec_IntFreeP( &pAig->vGateClasses );
                pAig->vGateClasses = Ga2_ManAbsTranslate( p );
                // check if the number of objects is below limit
                if ( pPars->nRatioMin && Vec_IntSize(p->vAbs) >= p->nMarked * pPars->nRatioMin / 100 )
                {
                    Status = l_Undef;
                    goto finish;
                }
            }
            // check the number of stable frames
            if ( p->pPars->nFramesNoChange == p->pPars->nFramesNoChangeLim )
            {
                // dump the model into file
                if ( p->pPars->fDumpVabs || p->pPars->fDumpMabs )
                {
                    char Command[1000];
                    Abc_FrameSetStatus( -1 );
                    Abc_FrameSetCex( NULL );
                    Abc_FrameSetNFrames( f );
                    sprintf( Command, "write_status %s", Extra_FileNameGenericAppend((char *)(p->pPars->pFileVabs ? p->pPars->pFileVabs : "glabs.aig"), ".status"));
                    Cmd_CommandExecute( Abc_FrameGetGlobalFrame(), Command );
                    Ga2_GlaDumpAbsracted( p, pPars->fVerbose );
                }
                // call the prover
                if ( p->pPars->fCallProver )
                {
                    // cancel old one if it is proving
                    if ( iFrameTryToProve >= 0 )
                        Gia_GlaProveCancel( pPars->fVerbose );
                    // prove new one
                    Gia_GlaProveAbsracted( pAig, pPars->fSimpProver, pPars->fVeryVerbose );
                    iFrameTryToProve = f;
                    p->nPdrCalls++;
                }
                // speak to the bridge
                if ( Abc_FrameIsBridgeMode() )
                {
                    // cancel old one if it was sent
                    if ( fOneIsSent )
                        Gia_Ga2SendCancel( p, pPars->fVerbose );
                    // send new one 
                    Gia_Ga2SendAbsracted( p, pPars->fVerbose );
                    fOneIsSent = 1;
                }
            }
            // // SAUMYA: Terminate when we solved nFrameNew frames from nFrameStart
            // if ( p->pPars->iFrameProved >= nFrameStart + nFrameNew )
            // {
            //     Abc_Print( 1, "Stopping after solving %d new frames from frame %d.\n", nFrameNew, nFrameStart );
            //     Status = l_Undef;
            //     if ( p->pPars->fIsOrigPO )
            //         fSavedState = 1;            // To save the current state of abstraction
            //     goto finish;
            // }
            // if abstraction grew more than a certain percentage, force a restart
            if ( pPars->nRatioMax == 0 )
                continue;
            if ( c > 0 && (f > 20 || Vec_IntSize(p->vAbs) > 100) && Vec_IntSize(p->vAbs) - nAbsOld >= nAbsOld * pPars->nRatioMax / 100 )
            {
                if ( p->pPars->fVerbose )
                Abc_Print( 1, "Forcing restart because abstraction grew from %d to %d (more than %d %%).\n", 
                    nAbsOld, Vec_IntSize(p->vAbs), pPars->nRatioMax );

                // SAUMYA: To save the current state of abstraction, so that we can resume from it later
                // if ( pPars->fIsOrigPO && f == iFrameRestart && pPars->fAllowSwitch )
                // {
                //     Abc_Print( 1, "GLA terminated because of 2 consecutive restart! Saved the state successfully!!\n" );
                //     iFrameStall = f;
                //     fSavedState = 1;
                //     goto finish;
                // }
                // iFrameRestart = f;
                break;
            }
        }
    }
finish:
    if ( p->pSat )
        Prf_ManStopP( &p->pSat->pPrf2 );
    // cancel old one if it is proving
    if ( iFrameTryToProve >= 0 )
        Gia_GlaProveCancel( pPars->fVerbose );
    // analize the results
    if ( !p->fUseNewLine )
        Abc_Print( 1, "\n" );
    if ( RetValue == 1 )
        Abc_Print( 1, "GLA completed %d frames and proved abstraction derived in frame %d  ", p->pPars->iFrameProved+1, iFrameTryToProve );
    else if ( pAig->pCexSeq == NULL )
    {
        Vec_IntFreeP( &pAig->vGateClasses );
        pAig->vGateClasses = Ga2_ManAbsTranslate( p );
        if ( p->pSat && p->pPars->nTimeOut && Abc_Clock() >= p->pSat->nRuntimeLimit ) 
            Abc_Print( 1, "GLA reached timeout %d sec in frame %d with a %d-stable abstraction.    ", p->pPars->nTimeOut, p->pPars->iFrameProved+1, p->pPars->nFramesNoChange );
        else if ( p->pSat && pPars->nConfLimit && sat_solver2_nconflicts(p->pSat) >= pPars->nConfLimit )
            Abc_Print( 1, "GLA exceeded %d conflicts in frame %d with a %d-stable abstraction.  ", pPars->nConfLimit, p->pPars->iFrameProved+1, p->pPars->nFramesNoChange );
        else if ( pPars->nRatioMin2 && Vec_IntSize(p->vAbs) >= p->nMarked * pPars->nRatioMin2 / 100 )
            Abc_Print( 1, "GLA found that the size of abstraction exceeds %d %% in frame %d during refinement.  ", pPars->nRatioMin2, p->pPars->iFrameProved+1 );
        else if ( pPars->nRatioMin && Vec_IntSize(p->vAbs) >= p->nMarked * pPars->nRatioMin / 100 )
            Abc_Print( 1, "GLA found that the size of abstraction exceeds %d %% in frame %d.  ", pPars->nRatioMin, p->pPars->iFrameProved+1 );
        else
            Abc_Print( 1, "GLA finished %d frames and produced a %d-stable abstraction.  ", p->pPars->iFrameProved+1, p->pPars->nFramesNoChange );
        p->pPars->iFrame = p->pPars->iFrameProved;
    }
    else
    {
        if ( p->pPars->fVerbose )
            Abc_Print( 1, "\n" );
        if ( !Gia_ManVerifyCex( pAig, pAig->pCexSeq, 0 ) )
            Abc_Print( 1, "    Gia_ManPerformGlaOld(): CEX verification has failed!\n" );
        Abc_Print( 1, "True counter-example detected in frame %d.  ", f );
        p->pPars->iFrame = f - 1;
        Vec_IntFreeP( &pAig->vGateClasses );
        RetValue = 0;
    }
    Abc_PrintTime( 1, "Time", Abc_Clock() - clk );
    if ( p->pPars->fVerbose )
    {
        p->timeOther = (Abc_Clock() - clk) - p->timeUnsat - p->timeSat - p->timeCex - p->timeInit;
        ABC_PRTP( "Runtime: Initializing", p->timeInit,   Abc_Clock() - clk );
        ABC_PRTP( "Runtime: Solver UNSAT", p->timeUnsat,  Abc_Clock() - clk );
        ABC_PRTP( "Runtime: Solver SAT  ", p->timeSat,    Abc_Clock() - clk );
        ABC_PRTP( "Runtime: Refinement  ", p->timeCex,    Abc_Clock() - clk );
        ABC_PRTP( "Runtime: Other       ", p->timeOther,  Abc_Clock() - clk );
        ABC_PRTP( "Runtime: TOTAL       ", Abc_Clock() - clk, Abc_Clock() - clk );
        if ( p->pSat )
            Ga2_ManReportMemory( p );
    }
    if ( fSavedState )
    {
        Abc_Print( 1, "GLA terminated because of restart! Saved the state successfully!!\n" );
        Ga2_ManDetatchState( p, iFrameStall );
    }

//    Ga2_ManDumpStats( p->pGia, p->pPars, p->pSat, p->pPars->iFrameProved, 0 );
    Vec_IntFreeP( &Glr_vEncoded );
    Glr_nFramesEnc = 0;

    if ( Glr_Probe )
    {
        Gia_Obj_t * pObj; int k; char * pName;
        Glr_Probe->retVal  = RetValue;
        Glr_Probe->nFrames = p->pPars->iFrameProved + 1;
        Glr_Probe->nConfs  = nConfsPrev + (p->pSat ? sat_solver2_nconflicts(p->pSat) : 0);
        Glr_Probe->nCexes  = p->nCexes;
        Glr_Probe->nAbs    = Vec_IntSize( p->vAbs );
        if ( Glr_Probe->vFlopNames ) Vec_PtrFreeFree( Glr_Probe->vFlopNames );
        Glr_Probe->vFlopNames = Vec_PtrAlloc( 16 );
        Gia_ManForEachObjVec( p->vAbs, p->pGia, pObj, k )
            if ( Gia_ObjIsRo(p->pGia, pObj) && (pName = Gia_ObjCiName(p->pGia, Gia_ObjCioId(pObj))) && strncmp(pName, "GLR_FOLD_", 9) )
                Vec_PtrPush( Glr_Probe->vFlopNames, Abc_UtilStrsav(pName) );
    }

    Ga2_ManStop( p );
    fflush( stdout );
    return RetValue;
}

static void Glr_ManFreeGlobals()
{
    if ( Ga2_SavedState )
    {
        if ( Ga2_SavedState->pSat )
            sat_solver2_delete( Ga2_SavedState->pSat );
        Vec_IntFreeP( &Ga2_SavedState->vTriples );
        Vec_IntFreeP( &Ga2_SavedState->vAbsIds );
        Vec_PtrFreeFree( Ga2_SavedState->vFlopNames );
        ABC_FREE( Ga2_SavedState );
    }
    if ( Glr_vFrameTime )
    {
        Vec_VecFree( Glr_vFrameTime );
        Glr_vFrameTime = NULL;
    }
    if ( Glr_vFrameConf )
    {
        Vec_VecFree( Glr_vFrameConf );
        Glr_vFrameConf = NULL;
    }
    Vec_IntFreeP( &Glr_vEncoded );
    Glr_nFramesEnc = 0;
    Glr_nOrigBoost = 0;
    Glr_iOrigStallFrame = -1;
    Glr_iCurrProp = -1;
}

/**Function*************************************************************

  Synopsis    [Sub-property selection Criteria]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/

// SAUMYA: This function computes the sizes of the cones for each decomposed property and stores them in pMan->vPoSizes. The size of a cone is defined as the sum of the number of primary inputs, registers, and AND gates in the cone corresponding to each decomposed property output. 
static void Glr_ManConeSizes( Glr_Man_t * pMan )
{
    Gia_Man_t * pOne; int o;
    for ( o = 0; o < Gia_ManPoNum(pMan->pDecomp); o++ )
    {
        pOne = Glr_ManDupOnePONamed( pMan->pDecomp, o, pMan->pOrig );
        Vec_IntWriteEntry( pMan->vPoSizes, o, Gia_ManPiNum(pOne) + Gia_ManRegNum(pOne) + Gia_ManAndNum(pOne) );
        Gia_ManStop( pOne );
    }
}


// To select the next sub-property based on the score, where the score is computed on the abstraction of P and Pi
static int Glr_ManSelectPo( Glr_Man_t * pMan, Gia_Man_t * pParent )
{
    Vec_Ptr_t * vAp = !pMan->pSubs ? NULL : Ga2_SavedState ? Ga2_SavedState->vFlopNames : Glr_ManGetAbsFlopNames( pParent );
    char * pName; int i, k, nCom, nApi, iBest = -1;
    double Score = -1.0, Best = -1.0;
    // Traversing over each PO
    for ( i = 0; i < Vec_IntSize(pMan->vPoSizes); i++ )
    {
        // If it was picked before, we skip it
        // if ( Vec_IntEntry(pMan->vPoPicked, i) )
        //     continue;

        // Score computation: Score = (number of common flop names between the property abstraction and the sub-property abstraction) * (number of flop names in the sub-property - number of common flop names) / (number of flop names in the sub-property)
        Score = -1.0;
        if ( vAp && pMan->pSubs[i].vFlopNames && (nApi = Vec_PtrSize(pMan->pSubs[i].vFlopNames)) )
        {
            nCom = 0;
            Vec_PtrForEachEntry( char *, pMan->pSubs[i].vFlopNames, pName, k )
                nCom += ( Vec_PtrFindStr( vAp, pName ) >= 0 );
            // Score = (double)nCom * (nApi - nCom) / nApi;
            Score = (nCom > 0 && nApi > nCom) ? (double)nCom / (nApi - nCom) : -1.0;
            Abc_Print( 1, "Sub-property %d: nCom = %d, nApi = %d, Score = %.2f\n", i, nCom, nApi, Score );
        }
        // We check, if the score is max or not, in case of tie, we prefer the sub-property that is not selected before
        if ( iBest == -1 || Score > Best || (Score == Best && Vec_IntEntry(pMan->vPoPicked, i) < Vec_IntEntry(pMan->vPoPicked, iBest)) )
            iBest = i, Best = Score;
    }
    if ( Best < 0.0 )
    {
        Abc_Print( 1, "No sub-property has any common flop names with the property abstraction\n" );
        iBest = -1;
    }
    if ( iBest >= 0 )
        Abc_Print( 1, "Selected sub-property %d with score %.2f and cone size %d\n", iBest, Best, Vec_IntEntry(pMan->vPoSizes, iBest) );
    if ( vAp && !Ga2_SavedState )
        Vec_PtrFreeFree( vAp );     
    return iBest;
}






/**Function*************************************************************

  Synopsis    [To implement the warm start for each sub-property to identify their utility, if selected]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
static void  Glr_ProbeFree( Glr_Man_t * p )
{
    int i;
    if ( p->pSubs == NULL )
        return;
    for ( i = 0; i < Gia_ManPoNum(p->pDecomp); i++ )
    {
        if ( p->pSubs[i].vFlopNames )
            Vec_PtrFreeFree( p->pSubs[i].vFlopNames );
    }
    ABC_FREE( p->pSubs );
}

// call BEFORE pDecomp is replaced by the folded network (uses the old PO count)
static void Glr_SubDrop( Glr_Man_t * p, int iPo )
{
    int n = Gia_ManPoNum( p->pDecomp );
    if ( p->pSubs == NULL ) return;
    if ( p->pSubs[iPo].vFlopNames ) Vec_PtrFreeFree( p->pSubs[iPo].vFlopNames );
    memmove( p->pSubs + iPo, p->pSubs + iPo + 1, sizeof(Glr_Probe_t) * (n - iPo - 1) );
}




static void Glr_ManWarmStart( Glr_Man_t * pMan, Abs_Par_t * pPars, abctime clkStop, int fVerbose )
{
    Abs_Par_t Pars = *pPars;
    Gia_Man_t * pOne;
    Glr_Probe_t * pS;
    int o, nPos = Gia_ManPoNum(pMan->pDecomp);

    Pars.fIsOrigPO = Pars.fUseSkip = Pars.fFrameBudget = Pars.fConfBudget = 0; // Disable the original PO, skip, frame budget and conflict budget for the warm start
    Glr_ProbeFree( pMan );
    pMan->pSubs = ABC_CALLOC( Glr_Probe_t, nPos );
    for ( o = 0; o < nPos; o++ )
        pMan->pSubs[o].retVal = -1;

    for ( o = 0; o < nPos; o++ )
    {
        if ( (Pars.nTimeOut = Abc_MinInt( pPars->nProbeTimeOut, Glr_TimeLeft(clkStop) )) <= 0 )
            break;                          // nTimeOut == 0 would mean "no limit"
        pS   = pMan->pSubs + o;
        pOne = Glr_ManDupOnePONamed( pMan->pDecomp, o, pMan->pOrig );
        Vec_IntWriteEntry( pMan->vPoSizes, o, Gia_ManPiNum(pOne) + Gia_ManRegNum(pOne) + Gia_ManAndNum(pOne) );
        // Vec_IntFreeP( &pOne->vGateClasses ); // cold start
        Pars.iFrameProved = -1;  Pars.nFramesNoChange = 0;
        Glr_iCurrProp = 1 + o;
        Glr_Probe = pS;
        Gia_ManPerformGlaReuse( pOne, &Pars );
        Glr_Probe = NULL;
        if ( fVerbose )
            Abc_Print( 1, "Probe PO %d: ret=%d depth=%d conf=%d cex=%d abs=%d flops=%d\n",
                o, pS->retVal, pS->nFrames, pS->nConfs, pS->nCexes, pS->nAbs, Vec_PtrSize(pS->vFlopNames) );
        Gia_ManStop( pOne );
        // If a true counterexample is found, then terminate immediately
        if ( pS->retVal == 0 )
            break;
    }
}






/**Function*************************************************************

  Synopsis    [Main driver for gate-level abstraction with abstraction reuse]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Gia_ManGlaReuse( Gia_Man_t * p, Abs_Par_t * pPars, int nMaxPOs, int nDecompTimeOut, int fCheck, int fVerbose )
{
    Gia_Man_t * pSmallest;          
    int retValue = -1, fDecomposed = 0, iPoSmallest = -1, nSmallest = ABC_INFINITY;        // nSmallest holds the size of the smallest cone found so far
    Glr_Man_t * pMan = NULL;
    // Time to termination
    abctime clkOverallTime = Abc_Clock(), clkStop = Abc_Clock() + (abctime)pPars->nTimeOut * CLOCKS_PER_SEC;
    abctime remTime;
    int nParentTime = 0;           // nParentTime is the time in secs that the parent property is solved for
    int iFrameProved = -1;
    int TimeOut = pPars->nTimeOut;
    

    Abc_Print( 1, "Starting gate-level abstraction with abstraction reuse...\n" );
    Glr_ManFreeGlobals();  // Free any previously saved state or global variables
    // Assign names to the flops in the original network
    Glr_ManAssignNames( p );

    // Perform gate level abstraction with abstraction reuse
    while ( 1 )
    {
        remTime = Glr_TimeLeft( clkStop );
        if ( remTime == 0 )
        {
            Abc_Print( 1, "TIMEOUT!!\n" );
            break;
        }

        Abc_Print( 1, "Remaining time: %d seconds\n", remTime );
        fflush( stdout );

        // Perform gate-level abstraction on the original undecomposed single property network
        if ( Ga2_SavedState )
        {
            Abc_Print( 1, "Restarting gate-level abstraction with abstraction reuse...\n" );
            pPars->fUseSkip = 1;        // Use skip check when resuming from saved state
        }
        else
        {
            Abc_Print( 1, "Performing gate-level abstraction with fresh solver state...\n" );
            pPars->fUseSkip = 0;        // Do not use skip check when starting fresh
        }
        pPars->nTimeOut = remTime;                                                     // Update the timeout to the remaining time
        pPars->fIsOrigPO = 1;       
        pPars->iFrameProved = iFrameProved;
        pPars->nFramesNoChange = 0;   
        Glr_iCurrProp = 0;                                                             // This is the original PO
        pPars->fFrameBudget = 0;
        pPars->fAllowSwitch = 0;                                                                 // No frame budget for the original network, as we dont want anymore switches
        pPars->fConfBudget = 1;
        abctime clkParent = Abc_Clock();
        retValue = Gia_ManPerformGlaReuse( p, pPars );                                 // Perform gate-level abstraction with abstraction reuse on the original network
        iFrameProved = pPars->iFrameProved;                                            // Update the last proved frame for the next iteration
        nParentTime = (int)( (Abc_Clock() - clkParent) / CLOCKS_PER_SEC);                                              // Update the time spent on the parent property


        // Result of performing gate level abstraction on the single property design
        if ( retValue == 1 )                // UNSAT proved
        {
            Abc_Print( 1, "Gate-level abstraction with abstraction reuse completed successfully.\n" );
            break;
        }
        else if ( retValue == 0 )           // SAT found
        {
            Abc_Print( 1, "Counter-example found during gate-level abstraction with abstraction reuse.\n" );
            break;
        }
        
        // If the result is undecided, we move to the sub-properties
        Abc_Print( 1, "Gate-level abstraction with abstraction reuse undecided. Restarting...\n" );
        
        // Decompose the original PO into multiple POs
        remTime = Glr_TimeLeft( clkStop );
        if ( remTime == 0 )
        {
            Abc_Print( 1, "TIMEOUT!!\n" );
            break;
        }
        if ( !fDecomposed )
        {
            pMan = Glr_ManDecompose( p, nMaxPOs, nDecompTimeOut, fVerbose );

            // If decomposition failed, then we perform gla on the original network, without any termination criteria for the whole remaining time
            if ( !pMan || pMan->DecType == GLR_DEC_NONE )
            {
                Abc_Print( 1, "No decomposition performed. Proceeding with gate-level abstraction on the original network.\n" );
                fallback:
                remTime = Glr_TimeLeft( clkStop );
                if ( remTime == 0 )
                {
                    Abc_Print( 1, "TIMEOUT!!\n" );
                    break;
                }
                pPars->nTimeOut = remTime;                                             // Update the timeout to the remaining time
                pPars->fIsOrigPO = 1;                                                  // This is the original PO
                pPars->iFrameProved = iFrameProved;
                pPars->nFramesNoChange = 0;  
                pPars->fFrameBudget = 0;                                                        // No frame budget for the original network, as we dont want anymore switches
                pPars->fConfBudget = 0;                                                        // No conflict budget for the original network, as we dont want any more switches
                pPars->fFrameBudget = 0;                                                        // No frame budget for the original network, as we dont want anymore switches
                pPars->fAllowSwitch = 0;
                if ( Ga2_SavedState )
                {
                    Abc_Print( 1, "Restarting gate-level abstraction with abstraction reuse...\n" );
                    pPars->fUseSkip = 1;        // Use skip check when resuming from saved state
                }
                Glr_iCurrProp = 0;                                                         // This is the original PO
                retValue = Gia_ManPerformGlaReuse( p, pPars );
                break;                                                                     // Terminating after completing (whether UNDET / SAT / UNSAT) GLA on the original network
            }
            else
            {
                fDecomposed = 1;
                // Otherwise, we pick the smallest cone from the decomposed network, forward it the abstraction of the original PO, and perform gla on it
                Abc_Print( 1, "Decomposition completed! Now selecting the apt sub-property.\n" );
                if ( pPars->nProbeTimeOut > 0 )
                {
                    Glr_ManWarmStart( pMan, pPars, clkStop, fVerbose );
                    // Sweep over the POs and check the status, if 1 (UNSAT) then fold
                    for ( int o = Gia_ManPoNum(pMan->pDecomp) - 1; o >= 0 && retValue != 1; o-- )
                    {
                        Gia_Man_t * pFolded;
                        if ( pMan->pSubs[o].retVal == 0 )
                        {
                            Abc_Print( 1, "Sub-Property %d has a counterexample. Hence terminating.\n", o );
                            retValue = 0;
                            break;
                        }
                        if ( pMan->pSubs[o].retVal != 1 )
                            continue;
                            
                        Abc_Print( 1, "Property %d Proved in probe\n", o );
                        if ( Gia_ManPoNum( pMan->pDecomp ) == 1 )
                        {  
                            retValue = 1;
                            break;
                        }
                        pFolded = Gia_Fold( pMan->pDecomp, o );
                        Glr_SubDrop( pMan, o );                 // delete the probe details of property o, before pDecomp changes (uses old PO count)
                        Gia_ManStop( pMan->pDecomp );
                        pMan->pDecomp = pFolded;
                        Vec_IntDrop( pMan->vPoSizes, o );
                        Vec_IntDrop( pMan->vPoPicked, o );
                        Glr_VecDropLevel( Glr_vFrameTime, 1 + o );
                        Glr_VecDropLevel( Glr_vFrameConf, 1 + o );
                        assert( Vec_IntSize(pMan->vPoSizes) == Gia_ManPoNum(pMan->pDecomp) );                          
                    }
                    if ( retValue == 1 || retValue == 0 )
                    {
                        Abc_Print( 1, "All sub-properties proved / CEX is found. Hence terminating.\n" );
                        break;
                    }
                }
                else
                {
                    // Logic for selecting sub-property based on COI size
                }
            }
        }


        // Otherwise, we pick the smallest cone from the decomposed network, forward it the abstraction of the original PO, and perform gla on it
        Abc_Print( 1, "Picking the smallest cone.\n" );
        // Pick the smallest unpicked PO from the decomposed network
        nSmallest = ABC_INFINITY;
        if ( pMan->vPoPicked && Vec_IntCountZero(pMan->vPoPicked) == 0 )
        {
            Abc_Print( 1, "All POs have been picked once. Hence clearing the flag vector.\n" );
            Vec_IntFill( pMan->vPoPicked, Gia_ManPoNum(pMan->pDecomp), 0 );                     // Clear the flag vector if all POs have been picked once
        }
        iPoSmallest = Glr_ManSelectPo( pMan, p );

        if ( iPoSmallest > -1 )
        {
            Vec_IntWriteEntry( pMan->vPoPicked, iPoSmallest, 1 );                               // Mark this PO as picked
            pSmallest = Glr_ManDupOnePONamed( pMan->pDecomp, iPoSmallest, pMan->pOrig );        // Extract one PO from the decomposed network, along with copying the flops from the original property
            nSmallest = Gia_ManPiNum(pSmallest) + Gia_ManRegNum(pSmallest) + Gia_ManAndNum(pSmallest);      // To get the actualy size of the smallest cone, as there might have been some fold performed
            Abc_Print( 1, "Smallest cone found for PO %d with size %d\n", iPoSmallest, nSmallest );
            remTime = Glr_TimeLeft( clkStop );
            if ( remTime == 0 )
            {
                Abc_Print( 1, "TIMEOUT!!\n" );
                break;
            }
            pPars->nTimeOut = Abc_MinInt( remTime, Abc_MaxInt( 1, nParentTime ) );                                  // Update the timeout to the remaining time
            Abc_Print( 1, "Time limit for this sub-property: %d seconds\n", pPars->nTimeOut );
            pPars->fIsOrigPO = 0;       
            pPars->iFrameProved = iFrameProved;                                                        // This is not the original PO
            pPars->fUseSkip = 1;      
            pPars->iFrameProved = -1;                                                        // This is not the original PO
            pPars->fUseSkip = 0;      
            pPars->nFramesNoChange = 0;   
            pPars->fConfBudget = 0;                                                        // No conflict budget for the sub-property, as we dont want any more switches  
            pPars->fFrameBudget = 0;                                                        // No frame budget for the sub-property, as we dont want any more switches
            pPars->fAllowSwitch = 0;
            Glr_iCurrProp = 1 + iPoSmallest;                                                        // Start from the last proved frame
            retValue = Gia_ManPerformGlaReuse( pSmallest, pPars );
            // Glr_ManGetAbsFlopNames( pSmallest );

            if ( retValue == 1 )                                                                // UNSAT proved, add this as a constraint to the decomposed network
            {
                Gia_Man_t * pFolded;
                Abc_Print( 1, "Gate-level abstraction with abstraction reuse completed successfully.\n" );
                if ( Gia_ManPoNum( pMan->pDecomp ) == 1 )
                {  
                    Gia_ManStop( pSmallest );
                    break;
                }
                pFolded = Gia_Fold( pMan->pDecomp, iPoSmallest );
                Glr_SubDrop( pMan, iPoSmallest );
                Gia_ManStop( pMan->pDecomp );
                pMan->pDecomp = pFolded;
                Vec_IntDrop( pMan->vPoSizes, iPoSmallest );
                Vec_IntDrop( pMan->vPoPicked, iPoSmallest );
                Glr_VecDropLevel( Glr_vFrameTime, 1 + iPoSmallest );
                Glr_VecDropLevel( Glr_vFrameConf, 1 + iPoSmallest );
                assert( Vec_IntSize(pMan->vPoSizes) == Gia_ManPoNum(pMan->pDecomp) );
            }
            if ( retValue == 0 )                                                                // SAT found
            {
                Abc_Print( 1, "Counter-example found during gate-level abstraction of PO - %d with abstraction reuse.\n", iPoSmallest );
                break;
            }
            Glr_ManForwardToParent( p, pSmallest, fVerbose );                                               // Forward the abstraction of the smallest cone to its parents in the decomposed network
            Gia_ManStop( pSmallest );
        }
        goto fallback;                      // To allow only one parent-child switch
    }

    if ( pMan )
    {
        Glr_ProbeFree( pMan );
        Gia_ManStopP( &pMan->pDecomp );
        Vec_IntFreeP( &pMan->vPoSizes );
        Vec_IntFreeP( &pMan->vPoPicked );
        ABC_FREE( pMan );
    }
    
    Glr_ManFreeGlobals();
    
    Abc_Print( 1, "Total time for gate-level abstraction with abstraction reuse: %d seconds\n", (int)( (Abc_Clock() - clkOverallTime) / CLOCKS_PER_SEC ) );

    if ( retValue == -1 )
        Abc_Print( 1, "UNDET (status = %d, time = %ds): Gate-level abstraction with abstraction reuse terminated due to timeout.\n", retValue, TimeOut - Glr_TimeLeft( clkStop ) );
    else if ( retValue == 1 )
        Abc_Print( 1, "UNSAT (status = %d, time = %ds): Gate-level abstraction with abstraction reuse proved the property.\n", retValue, TimeOut - Glr_TimeLeft( clkStop ) );
    else 
        Abc_Print( 1, "SAT (status = %d, time = %ds): Counter-example found during gate-level abstraction with abstraction reuse.\n", retValue, TimeOut - Glr_TimeLeft( clkStop ) );

    return retValue;
}


/**Function*************************************************************

  Synopsis    [Main driver for gate-level abstraction without abstraction and constraint reuse]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Gia_ManGlaWithoutReuseMulti( Gia_Man_t * p, Abs_Par_t * pPars, int nMaxPOs, int nDecompTimeOut, int fCheck, int fVerbose )
{
    Glr_Man_t * pMan;
    Abs_Par_t  Pars;
    int o, Status, retValue = -1;
    abctime remTime, clkStop = Abc_Clock() + (abctime)pPars->nTimeOut * CLOCKS_PER_SEC;;
    

    Glr_ManFreeGlobals();  // Free any previously saved state or global variables
    // Assign names to the flops in the original network
    Glr_ManAssignNames( p );

    pMan = Glr_ManDecompose( p, nMaxPOs, nDecompTimeOut, fVerbose );

    // If decomposition failed, then we perform gla on the original network, without any termination criteria for the whole remaining time
    if ( !pMan || pMan->DecType == GLR_DEC_NONE )
    {
        Abc_Print( 1, "No decomposition performed. Proceeding with gate-level abstraction on the original network.\n" );
        remTime = Glr_TimeLeft( clkStop );
        if ( remTime == 0 )
        {
            Abc_Print( 1, "TIMEOUT!!\n" );
            return retValue;
        }
        pPars->nTimeOut = remTime;                                             // Update the timeout to the remaining time                                                      // This is the original PO
        retValue = Gia_ManPerformGla( p, pPars );
        return retValue;                                                                     // Terminating after completing (whether UNDET / SAT / UNSAT) GLA on the original network
    }
    else
    {
        for ( o = 0; o < Gia_ManPoNum(pMan->pDecomp); o++ )
        {
            Abc_Print( 1, "Performing gate-level abstraction on PO %d of the decomposed network.\n", o );
            Gia_Man_t * pOne = Glr_ManDupOnePONamed( pMan->pDecomp, o, pMan->pOrig );       // Extract one PO from the decomposed network
            Pars = *pPars;
            Pars.nTimeOut = 3600;
            Abc_Print( 1, "PO %d: PI = %d, FF = %d, AND = %d\n", o, Gia_ManPiNum(pOne), Gia_ManRegNum(pOne), Gia_ManAndNum(pOne) );
            Status = Gia_ManPerformGla( pOne, &Pars );
            Gia_ManStop( pOne );  
            if ( Status == 0 )
            {
                Abc_Print( 1, "SAT: Counter-example found during gate-level abstraction of PO %d.\n", o );
                retValue = 0;
                break;
            }
            else if ( Status == -1 )
            {
                Abc_Print( 1, "UNDET: Gate-level abstraction of PO %d terminated due to timeout.\n", o );
                retValue = -1;
                break;
            }
            else if ( Status == 1 )
            {
                Abc_Print( 1, "UNSAT: Gate-level abstraction of PO %d completed successfully.\n", o );
                retValue = 1;
            }
        }
    }

    if ( pMan )
    {
        Gia_ManStop( pMan->pDecomp );
        Gia_ManStop( pMan->pOrig );
        Vec_IntFreeP( &pMan->vPoSizes );
        Vec_IntFreeP( &pMan->vPoPicked );
        ABC_FREE( pMan );
    }

    Glr_ManFreeGlobals();

    return 0;
}
