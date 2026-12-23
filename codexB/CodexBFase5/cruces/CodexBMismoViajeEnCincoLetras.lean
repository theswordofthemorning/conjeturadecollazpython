import CodexBCincoEsElMinimo

/- Codex B · R188. Se puede cambiar el reloj de T por el de
   las V de dos entradas sin cambiar la clase identitaria.
   Dos colas idénticas de letras identifican al mismo entero. -/
namespace CodexBMismoViajeEnCincoLetras
open Salidas (T iterar sumar)
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U largo)
open CodexBRetornoDeLetras (primera sitio plazo comun inyectiva)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo avanza mantiene necesario)
open CodexBEncuentroDieciseis (viajero)
open CodexBEntradaDeTodos (proyecta destino)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j n : ℕ}
set_option maxHeartbeats 1500000

theorem visita (p : Sitio x) :
    Sitio (iterar i x) ↔ ∃ n, tiempo x n = i := by
  constructor
  · induction i using Nat.strong_induction_on generalizing x with
    | h i ih =>
      intro g
      by_cases e : i=0
      · exact ⟨0,by rw [tiempo,e]⟩
      have a : largo x ≤ i := le_of_not_gt (fun t=>primera p (by omega) t g)
      have k : i=largo x+(i-largo x) := by omega
      have h : Sitio (iterar (i-largo x) (U x)) := by
        rw [U,←sumar,←k];exact g
      obtain ⟨n,t⟩ := ih _ (by have := plazo x;omega : i-largo x < i) (sitio p) h
      exact ⟨n+1,by rw [tiempo,t,←k]⟩
  rintro ⟨n,rfl⟩
  rw [avanza]
  exact mantiene p _

theorem futuro (_p : Sitio x) (i : ℕ) :
    ∃ d n, d≤3 ∧ iterar (i+d) x=U^[n] x := by
  induction i with
  | zero => exact ⟨0,0,by decide,by rw [iterar];rfl⟩
  | succ i ih =>
    obtain ⟨_|d,n,l,h⟩ := ih
    · rw [add_zero] at h
      have u := plazo (U^[n] x)
      refine ⟨largo (U^[n] x)-1,n+1,by omega,?_⟩
      rw [show i+1+(largo (U^[n] x)-1) = i+largo (U^[n] x) by omega,sumar,h,
        Function.iterate_succ_apply']
      rfl
    exact ⟨d,n,by omega,by rw [show i+1+d = i+(d+1) by omega,h]⟩

def Reunion (x y : ℕ) := ∃ i j, U^[i] x=U^[j] y
def Misma (x y : ℕ) := ∀ i, lee (U^[i] x)=lee (U^[i] y)
def Cola (x y : ℕ) := ∃ i j, Misma (U^[i] x) (U^[j] y)

theorem identidad (p : Sitio x) (q : Sitio y) : Identicos x y ↔ Reunion x y := by
  rw [CodexBIdentidad.shortcut]
  constructor
  · rintro ⟨i,j,e⟩
    obtain ⟨d,n,_,f⟩ := futuro p i
    have a : iterar (j+d) y=U^[n] x := by rw [sumar,←e,←sumar,f]
    obtain ⟨m,t⟩ := (visita q (i:=j+d)).mp (by rw [a];exact mantiene p n)
    exact ⟨n,m,by rw [←avanza y m,t,a]⟩
  rintro ⟨i,j,e⟩
  exact ⟨tiempo x i,tiempo y j,by rw [avanza,avanza,e]⟩

theorem separa (p : Sitio x) (q : Sitio y) (t : Dibujo x y n)
    (e : x≠y) : 9*2^tiempo x n≤Nat.dist x y :=
  Nat.le_of_dvd (Nat.dist_pos_of_ne e)
    (CodexBCongruenciaDeTramos.distancia.mp (necesario p q t))

theorem misma (p : Sitio x) (q : Sitio y) : Misma x y ↔ x=y := by
  refine ⟨fun g=>?_,fun e i=>by rw [e]⟩
  by_contra e
  let n := Nat.dist x y
  have h := separa p q (n:=n) (fun i _=>g i) e
  have a := (CodexBPalabrasDeCincoLetras.cotas x n).1
  have b := Nat.lt_two_pow_self (n:=tiempo x n)
  change _ ≤ n at h
  omega

theorem cola (p : Sitio x) (q : Sitio y) : Identicos x y ↔ Cola x y := by
  rw [identidad p q]
  exact ⟨fun ⟨i,j,h⟩=>⟨i,j,(misma (mantiene p i) (mantiene q j)).mpr h⟩,
    fun ⟨i,j,h⟩=>⟨i,j,(misma (mantiene p i) (mantiene q j)).mp h⟩⟩

theorem propia (p : viajero x) (q : viajero y) :
    Misma (iterar 2 x) (iterar 2 y) ↔ x=y := by
  rw [misma (comun p).1 (comun q).1]
  exact ⟨inyectiva p q,congrArg _⟩

noncomputable def entrada (x : ℕ) := iterar 2 (proyecta x)

theorem entra (p : 0<x) : Sitio (entrada x) ∧ Identicos x (entrada x) := by
  obtain ⟨q,e⟩ := destino p
  exact ⟨(comun q).1,identicos_trans e ((CodexBIdentidad.shortcut ..).mpr
    ⟨2,0,by rw [iterar];rfl⟩)⟩

theorem todos (p : 0<x) (q : 0<y) :
    Identicos x y ↔ Cola (entrada x) (entrada y) := by
  obtain ⟨g,a⟩ := entra p
  obtain ⟨h,b⟩ := entra q
  rw [←cola g h]
  exact ⟨fun e=>identicos_trans (identicos_symm a) (identicos_trans e b),
    fun e=>identicos_trans a (identicos_trans e (identicos_symm b))⟩

end CodexBMismoViajeEnCincoLetras
#print axioms CodexBMismoViajeEnCincoLetras.visita
#print axioms CodexBMismoViajeEnCincoLetras.futuro
#print axioms CodexBMismoViajeEnCincoLetras.identidad
#print axioms CodexBMismoViajeEnCincoLetras.separa
#print axioms CodexBMismoViajeEnCincoLetras.misma
#print axioms CodexBMismoViajeEnCincoLetras.cola
#print axioms CodexBMismoViajeEnCincoLetras.propia
#print axioms CodexBMismoViajeEnCincoLetras.todos
