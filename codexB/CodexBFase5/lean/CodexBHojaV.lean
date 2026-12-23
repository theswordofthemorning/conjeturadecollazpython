import CodexBSumaSincrona
import CodexBPasoTernario

/- Codex B · Un impar múltiplo de tres no tiene antecesor impar.
   Después de dejarlo, la ruta entera evita los múltiplos de tres.
   El cambio x ↦ 64x+21 conserva el tipo y retrasa la reunión seis pasos. -/
namespace CodexBHojaV
open Salidas CodexBEntrada CodexBCancelarV CodexBCancelarTotal CodexBReglaV
open CodexBSincronia CodexBIdentidad IgualdadIdentitaria Finset
variable {s : Finset ℕ} {x y z i j n : ℕ}

def Hoja (x : ℕ) := x%6=3
instance (x : ℕ) : Decidable (Hoja x) := by unfold Hoja;infer_instance
def sube (x : ℕ) := 4*x+1
def otra (x : ℕ) := 64*x+21
def cadena (x n : ℕ) := otra^[n] x

theorem sin_tres (p : x%3≠0) (i : ℕ) : iterar i x%3≠0 := by
  induction i with
  | zero => exact p
  | succ i ih =>
    rw [CodexBVisita.paso]
    unfold T
    split <;> omega

theorem unica (p : Hoja x) (q : Hoja y) (e : iterar i x=y) : i=0 ∧ x=y := by
  cases i with
  | zero => exact ⟨rfl,e⟩
  | succ i =>
    unfold Hoja at p q
    have h : T x%3≠0 := by unfold T;split <;> omega
    have g : iterar (i+1) x%3≠0 := sin_tres h _
    omega

theorem escapa (f : Fija Cancela s) (p : x∈s) (q : Hoja x) : ¬Repite x := by
  intro h
  obtain ⟨k,e⟩ := exige f.2 p h
  have := (unica q q e).1
  omega

theorem separa (f : Fija Cancela s) (p : x∈s) (q : y∈s)
    (u : Hoja x) (v : Hoja y) (e : Identicos x y) : x=y := by
  rcases camino f.2 p q e with ⟨i,h⟩|⟨i,h⟩
  · exact (unica u v h).2
  exact (unica v u h).2.symm

theorem primera (p : x%2=1) : T (sube x)=2^2*T x := by
  unfold T sube
  norm_num
  split_ifs <;> omega

theorem tres (p : x%2=1) : Identicos x (sube x) :=
  (shortcut _ _).mpr ⟨1,2+1,by
    change T x=iterar 2 (T (sube x))
    rw [primera p,CodexBPasoTernario.baja]⟩

theorem hay (p : x%2=1) : ∃ y, Hoja y ∧ Identicos x y ∧ y≤16*x+5 := by
  rcases show x%6=3 ∨ x%6=5 ∨ x%6=1 by omega with h|h|h
  · exact ⟨x,h,identicos_refl _,by omega⟩
  · exact ⟨sube x,by unfold Hoja sube;omega,tres p,by unfold sube;omega⟩
  exact ⟨sube (sube x),by unfold Hoja sube;omega,
    identicos_trans (tres p) (tres (by unfold sube;omega)),by unfold sube;omega⟩

theorem miembro (p : Hoja x) : Hoja (otra x) := by unfold Hoja otra at *;omega

theorem paso (p : Hoja x) : iterar 7 (otra x)=T x := by
  have h : T (otra x)=2^6*T x := by
    unfold Hoja at p
    unfold T otra
    norm_num
    split_ifs <;> omega
  exact (congrArg (iterar 6) h).trans (CodexBPasoTernario.baja _ _)

theorem hojas (p : Hoja x) (n : ℕ) : Hoja (cadena x n) := by
  induction n with
  | zero => exact p
  | succ n h => rw [cadena,Function.iterate_succ_apply'];exact miembro h

theorem suma (p : Hoja x) (n : ℕ) : iterar (6*n+1) (cadena x n)=T x := by
  induction n with
  | zero => exact rfl
  | succ n h =>
    rw [show 6*(n+1)+1=7+6*n by omega,sumar,
      show cadena x (n+1)=otra (cadena x n) by rw [cadena,Function.iterate_succ_apply'];rfl,
      paso (hojas p _)]
    exact h

theorem misma (p : Hoja x) (n : ℕ) : Identicos (cadena x n) x :=
  (shortcut _ _).mpr ⟨_,1,suma p n⟩

theorem reloj (p : Hoja x) (q : ¬Repite x)
    (g : Coinciden (cadena x i) (cadena x j)) : i=j := by
  obtain ⟨d,h⟩ := g
  have e := posterior h (show d≤6*i+1+(6*j+1+d) by omega)
  conv at e => lhs; rw [sumar,suma p i]
  conv at e => rhs; rw [show 6*i+1+(6*j+1+d)=6*j+1+(6*i+1+d) by omega,sumar,suma p j]
  have l := fuga.mp q (show iterar (6*j+1+d+1) x=iterar (6*i+1+d+1) x from e)
  omega

end CodexBHojaV

#print axioms CodexBHojaV.separa
#print axioms CodexBHojaV.hay
#print axioms CodexBHojaV.escapa
#print axioms CodexBHojaV.suma
#print axioms CodexBHojaV.reloj

