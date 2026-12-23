import CodexBCuatroCifrasYElExtremo

/- Codex B · R252. La cifra compartida por B y E no puede
   repetirse para siempre. El primer símbolo distinto recupera
   las letras hacia atrás sin recurrir al tipo final. -/
namespace CodexBFinDeLosTres
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee Letra pos tabla inicio fin de_sitio)
open CodexBOchoFilas (U origen avanza concreta)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBCuatroCifrasYElExtremo (cifra Igual compara lectura)
open CodexBMismoViajeEnCincoLetras (misma identidad entrada entra)
open CodexBRetornoDeLetras (sitio)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n i : ℕ}
set_option maxHeartbeats 1600000

def Todos (x y : ℕ) := ∀ i, cifra (U^[i] x)=cifra (U^[i] y)
def Cola (x y : ℕ) := ∃ i j, Todos (U^[i] x) (U^[j] y)

theorem baja (p : Sitio x) (h : cifra x=3) : 5*U x≤2*x := by
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen p⟩)
  rw [cifra,(concreta f k).2.1] at h
  rw [(avanza f k).1]
  cases f <;> simp [tabla,inicio,fin,pos] at h ⊢ <;> omega

theorem recorta (h : Igual x y (n+1)) : Igual (U x) (U y) n :=
  fun i l=>by simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)

theorem tramo (p : Sitio x) (h : ∀ i<n, cifra (U^[i] x)=3) :
    5^n*U^[n] x≤2^n*x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have t := ih (sitio p) (fun i l=>by simpa only [Function.iterate_succ_apply] using h (i+1) (by omega))
    have v := Nat.mul_le_mul_left 5 t
    have b := Nat.mul_le_mul_left (2^n) (baja p (h 0 (by omega)))
    rw [Function.iterate_succ_apply,pow_succ,pow_succ]
    nlinarith only [v,b]

theorem termina (p : Sitio x) : ∃ j<x, cifra (U^[j] x)≠3 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have a : 0<x := by unfold Sitio at p;omega
    by_cases h : cifra x=3
    · have t := baja p h
      obtain ⟨j,l,v⟩ := ih (U x) (by omega) (sitio p)
      exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply];exact v⟩
    exact ⟨0,a,h⟩

theorem al_leer (h : cifra x=cifra y) (a : cifra x≠3) : lee x=lee y := by
  unfold cifra at h a
  revert h a
  cases lee x <;> cases lee y <;> decide

theorem recupera (p : Sitio x) (q : Sitio y) (h : Igual x y (n+1))
    (a : cifra (U^[n] x)≠3) : lee x=lee y := by
  have f := al_leer (h n (by omega)) a
  cases n with
  | zero => exact f
  | succ n =>
    have k := (compara p q (n:=n+1)).mpr
      ⟨fun i l=>h i (by omega),by rw [←de_sitio (mantiene p _),←de_sitio (mantiene q _),f]⟩
    exact k.1 0 (by omega)

theorem completo (p : Sitio x) (q : Sitio y) : Todos x y ↔ x=y := by
  refine ⟨fun h=>?_,fun e i=>by rw [e]⟩
  apply (misma p q).mp
  intro i
  obtain ⟨j,_,f⟩ := termina (mantiene p i)
  apply recupera (mantiene p i) (mantiene q i) _ f
  intro k _
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
  exact h _

theorem cola (p : Sitio x) (q : Sitio y) : Identicos x y ↔ Cola x y := by
  rw [identidad p q]
  exact ⟨fun ⟨i,j,h⟩=>⟨i,j,(completo (mantiene p i) (mantiene q j)).mpr h⟩,
    fun ⟨i,j,h⟩=>⟨i,j,(completo (mantiene p i) (mantiene q j)).mp h⟩⟩

theorem todos (p : 0<x) (q : 0<y) :
    Identicos x y ↔ Cola (entrada x) (entrada y) := by
  obtain ⟨g,a⟩ := entra p
  obtain ⟨h,b⟩ := entra q
  rw [←cola g h]
  exact ⟨fun e=>identicos_trans (identicos_symm a) (identicos_trans e b),
    fun e=>identicos_trans a (identicos_trans e (identicos_symm b))⟩

end CodexBFinDeLosTres
#print axioms CodexBFinDeLosTres.baja
#print axioms CodexBFinDeLosTres.tramo
#print axioms CodexBFinDeLosTres.termina
#print axioms CodexBFinDeLosTres.recupera
#print axioms CodexBFinDeLosTres.completo
#print axioms CodexBFinDeLosTres.cola
#print axioms CodexBFinDeLosTres.todos

