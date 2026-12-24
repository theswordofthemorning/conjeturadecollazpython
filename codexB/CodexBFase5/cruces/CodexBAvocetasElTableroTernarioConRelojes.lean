import CodexBAvocetasBloquesDeReglasQueVuelven

/- Codex B · R885 · Avocetas. El plazo se aplica por separado a los cuatro recorridos. Son suficientes las columnas de los dos niveles y sólo se examinan los sufijos no divisibles por tres. -/
namespace CodexBAvocetasElTableroTernarioConRelojes
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila nula_iff)
open CodexBAvocetasBorrarLasParejasDeIndices (lee)
open CodexBAvocetasCuatroListasParaTresNiveles (fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
open CodexBAvocetasHastaElDobleDelNivel (Piso Fase)
open CodexBAvocetasTransportarHastaLosDosSiguientes (Dos)
open CodexBAvocetasDosNivelesRecuperanElAnterior (dos)
open CodexBAvocetasTresNivelesYTodoElIntervalo (todos)
open CodexBAvocetasPreguntas (marca si conserva)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura encuentro)
open CodexBPendientesImpares (Cita)
open CodexBIdentidad (shortcut)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {n x y D w q j k : ℕ} {f : Fila}

def ramas (D y : ℕ) := fun j=>D*j+y
def nivel (D q : ℕ) := (List.range D).all fun y=>
  decide (y%3=0) || acierta q (ramas D y)
def tablero (w q : ℕ) := nivel (3^(w+1)) q && nivel (3^(w+2)) q

theorem lee_nivel (D q : ℕ) : nivel D q=true ↔
    ∀ y, y%3≠0 → y<D → acierta q (ramas D y)=true := by
  simp only [nivel,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨fun h i a b=>(h i b).resolve_left a,fun h i a=>or_iff_not_imp_left.mpr (fun b=>h i b a)⟩

theorem paridad (u : Respeta f) (e : acierta q (ramas D y)=true) :
    cuatro f D y=false := by
  obtain ⟨k,p,b,c⟩ := (lectura ..).mp e
  have l := u (encuentro b)
  have a := u (encuentro c)
  interval_cases k <;>
    norm_num [ramas,izq,der,cuatro,fila,lee,show D*2=2*D by ring,show D*3=3*D by ring] at l a ⊢ <;>
    rw [l,a] <;> simp [Bool.xor_left_comm]

theorem fuerza (u : Respeta f) (e : nivel D q=true) : Fase D f :=
  fun y p v=>paridad u ((lee_nivel ..).mp e y p v)

theorem intervalo (u : Respeta f) (c : 0<w) (h : tablero w q=true) : Piso (36*3^w) f := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact (dos u c).mp ⟨fuerza u a,fuerza u b⟩

end CodexBAvocetasElTableroTernarioConRelojes
#print axioms CodexBAvocetasElTableroTernarioConRelojes.lee_nivel
#print axioms CodexBAvocetasElTableroTernarioConRelojes.paridad
#print axioms CodexBAvocetasElTableroTernarioConRelojes.fuerza
#print axioms CodexBAvocetasElTableroTernarioConRelojes.intervalo
