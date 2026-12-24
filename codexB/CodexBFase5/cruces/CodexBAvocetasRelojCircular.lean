import CodexBAvocetasUmbral
import CodexBNingunMargenConstante

/- Codex B · R659 · Avocetas. La fase del ciclo y el residuo se repiten tras un número explícito de vueltas. Para márgenes 0 y 1 basta una vuelta. -/
namespace CodexBAvocetasRelojCircular
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBNingunMargenConstante (nueve)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def vueltas (e : ℕ) := if e≤1 then 1 else 2^(e-3+1)
def Estado (e d x : ℕ) := (iterar d x,3^peso d x % 2^e)

variable {x h d s : ℕ}

theorem positiva (e : ℕ) : 0<vueltas e := by unfold vueltas;split <;> positivity

theorem periodo (e : ℕ) : 3^vueltas e ≡ 1 [MOD 2^e] := by
  rw [vueltas]
  split
  next v => interval_cases e <;> decide
  obtain ⟨z,g⟩ := nueve (e-3)
  have u : 2^e ∣ 2^(e-3+3) :=
    pow_dvd_pow (2:ℕ) (by omega)
  rw [g]
  obtain ⟨b,f⟩ := u
  unfold Nat.ModEq
  rw [f,mul_assoc,Nat.add_mul_mod_self_left]

theorem rota (l : iterar s (iterar h x)=iterar h x) (v : h≤d) :
    iterar s (iterar d x)=iterar d x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [sumar,←sumar,add_comm,sumar,l]

theorem retorna (l : iterar s x=x) (n : ℕ) :
    iterar (n*s) x=x ∧ peso (n*s) x=n*peso s x := by
  induction n with
  | zero => simp [iterar,peso]
  | succ n ih =>
    rw [Nat.succ_mul,sumar,Cota.sumaPeso,ih.1,ih.2,Nat.succ_mul]
    exact ⟨l,rfl⟩

theorem circulo (l : iterar s (iterar h x)=iterar h x) (v : h≤d) (e : ℕ) :
    Estado e (d+vueltas e*s) x = Estado e d x := by
  obtain ⟨b,f⟩ := retorna (rota l v) (vueltas e)
  unfold Estado
  rw [sumar,Cota.sumaPeso,b,f,pow_add,pow_mul]
  have r := ((periodo e).pow (peso s (iterar d x))).mul_left (3^peso d x)
  rw [one_pow,mul_one] at r
  exact Prod.ext rfl r

end CodexBAvocetasRelojCircular
#print axioms CodexBAvocetasRelojCircular.positiva
#print axioms CodexBAvocetasRelojCircular.periodo
#print axioms CodexBAvocetasRelojCircular.rota
#print axioms CodexBAvocetasRelojCircular.retorna
#print axioms CodexBAvocetasRelojCircular.circulo
