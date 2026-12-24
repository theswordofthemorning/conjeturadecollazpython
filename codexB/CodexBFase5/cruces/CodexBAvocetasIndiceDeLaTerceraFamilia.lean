import CodexBAvocetasLasTresTandasDePares

/- Codex B · R799 · Avocetas. El resto módulo 81 determina si hay un índice para las tres tandas. De haberlo, una división exacta proporciona ese índice. -/
namespace CodexBAvocetasIndiceDeLaTerceraFamilia
open CodexBAvocetasLasTresTandasDePares (tiempo Ecuacion ida vuelta)
open CodexBAvocetasCuentaDeUnaFibra (base grupo miembro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def izquierda (a b : ℕ) := 36+3*2^a+2^(a+1+b)
def derecha (a b c : ℕ) := 2^tiempo a b c*152
def Activa (a b c : ℕ) := izquierda a b%81=derecha a b c%81
instance (a b c : ℕ) : Decidable (Activa a b c) := by unfold Activa;infer_instance
def indice (a b c : ℕ) := (derecha a b c-izquierda a b)/81

theorem cabe (a b c : ℕ) : izquierda a b+81≤derecha a b c := by
  have l := Nat.pow_le_pow_right (by decide : 0<2) (by omega : a≤a+1+b)
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show a+1+b≤tiempo a b c by unfold tiempo;omega)
  have p : 0<2^a := by positivity
  unfold izquierda derecha
  omega

theorem ecuacion (a b c i : ℕ) :
    Ecuacion a b c (base i) 152 ↔ Activa a b c ∧ i=indice a b c := by
  have e : Ecuacion a b c (base i) 152 ↔ izquierda a b+81*i=derecha a b c := by
    unfold Ecuacion base izquierda derecha
    omega
  rw [e,Activa,indice]
  have := cabe a b c
  omega

theorem valido {a b c : ℕ} (e : Activa a b c) :
    0 < indice a b c ∧ indice a b c∈grupo (tiempo a b c) 2 152 := by
  have v := (ecuacion ..).mpr ⟨e,rfl⟩
  have := cabe a b c
  exact ⟨by unfold indice;omega,(miembro ..).mpr (vuelta v)⟩

theorem todos (j i : ℕ) : i∈grupo j 2 152 ↔
    ∃ a b c, j=tiempo a b c ∧ Activa a b c ∧ i=indice a b c := by
  constructor
  · intro e
    obtain ⟨a,b,c,h,t⟩ := ida ((miembro ..).mp e)
    exact ⟨a,b,c,h,(ecuacion ..).mp t⟩
  rintro ⟨a,b,c,rfl,e,rfl⟩
  exact (valido e).2

end CodexBAvocetasIndiceDeLaTerceraFamilia
#print axioms CodexBAvocetasIndiceDeLaTerceraFamilia.cabe
#print axioms CodexBAvocetasIndiceDeLaTerceraFamilia.ecuacion
#print axioms CodexBAvocetasIndiceDeLaTerceraFamilia.valido
#print axioms CodexBAvocetasIndiceDeLaTerceraFamilia.todos
