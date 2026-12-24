import CodexBAvocetasCientoOchoSemillas

/- Codex B · R802 · Avocetas. La fecha y el índice determinan las tres tandas. La menor potencia de dos localiza el primer impar y la siguiente localiza el segundo. -/
namespace CodexBAvocetasNoHayDosCodigos
open CodexBAvocetasLasTresTandasDePares (tiempo Ecuacion ida vuelta)
open CodexBAvocetasCuentaDeUnaFibra (base grupo miembro)
open CodexBAvocetasIndiceDeLaTerceraFamilia (Activa indice ecuacion)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e f x y : ℕ}

theorem primera (l : a<d) (b e : ℕ) :
    2^a*(3+2*2^b)≠2^d*(3+2*2^e) := by
  intro h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a+1≤d from l)
  rw [add_assoc,pow_add _ a,mul_assoc] at h
  have t := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a) h
  rw [pow_add,pow_one,mul_assoc] at t
  omega

theorem unicas (u : Ecuacion a b c x y) (v : Ecuacion d e f x y)
    (h : tiempo a b c=tiempo d e f) : a=d ∧ b=e ∧ c=f := by
  unfold Ecuacion at u v
  rw [h] at u
  have g : 3*2^a+2^(a+1+b)=3*2^d+2^(d+1+e) := by omega
  have p : 2^a*(3+2*2^b)=2^d*(3+2*2^e) := by
    rw [show 2^a*(3+2*2^b)=3*2^a+2^(a+1+b) by ring,g];ring
  have t : a=d := by
    rcases lt_trichotomy a d with l|l|l
    · exact False.elim (primera l b e p)
    · exact l
    exact False.elim (primera l e b p.symm)
  subst d
  have k := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a) p
  have r : 2^b=2^e := by omega
  have q := (Nat.pow_right_injective (by decide : 2≤2)) r
  unfold tiempo at h
  omega

theorem determinan (u : Activa a b c) (v : Activa d e f)
    (h : tiempo a b c=tiempo d e f) (t : indice a b c=indice d e f) : a=d ∧ b=e ∧ c=f :=
  unicas ((ecuacion ..).mpr ⟨u,rfl⟩) ((ecuacion ..).mpr ⟨v,t⟩) h

end CodexBAvocetasNoHayDosCodigos
#print axioms CodexBAvocetasNoHayDosCodigos.primera
#print axioms CodexBAvocetasNoHayDosCodigos.unicas
#print axioms CodexBAvocetasNoHayDosCodigos.determinan
