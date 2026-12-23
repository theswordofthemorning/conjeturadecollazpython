import CodexBReduccionClasica

/- Codex B · El número de impares de T tiene distribución binomial
   exacta sobre los 2^d primeros parámetros de toda recta de paso
   impar. Las rectas pueden compartir parámetro. -/
namespace CodexBRepartoBinomial
open Salidas Reinicios Finset
variable {a b x y d : ℕ}

def suma (d x a : ℕ) (f : ℕ → ℕ) :=
  ∑ t ∈ range (2^d), f (peso d (x+a*t))

theorem hijos (p : Odd a) (d x t : ℕ) (f : ℕ → ℕ) :
    f (peso (d+1) (x+a*t))+f (peso (d+1) (x+a*(2^d+t)))=
    f (peso d (x+a*t))+f (peso d (x+a*t)+1) := by
  rw [show x+a*(2^d+t)=(x+a*t)+2^d*a by ring,
    CodexBImparesDistintos.peso_uno,CodexBImparesDistintos.peso_uno,
    (alzar _ _ _).1,(alzar _ _ _).2]
  have v := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=peso d (x+a*t))).mul p)
  rw [Nat.add_mod _ (3^_*a),v]
  rcases Nat.mod_two_eq_zero_or_one (iterar d (x+a*t)) with l|l
  · rw [l,add_zero]
  rw [l,add_comm (f _) (f _)]
  simp

theorem paso (p : Odd a) (d x : ℕ) (f : ℕ → ℕ) :
    suma (d+1) x a f=suma d x a f+suma d x a (fun i=>f (i+1)) := by
  unfold suma
  rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl (fun t _=>hijos p d x t f)

theorem iguales (p : Odd a) (q : Odd b) (d x y : ℕ) (f : ℕ → ℕ) :
    suma d x a f=suma d y b f := by
  induction d generalizing f with
  | zero => simp [suma,peso]
  | succ d ih => rw [paso p,paso q,ih f,ih (fun i=>f (i+1))]

theorem distribucion (p : Odd a) (d x k : ℕ) :
    suma d x a (fun n=>if n=k then 1 else 0)=d.choose k := by
  induction d generalizing k with
  | zero => cases k <;> simp [suma,peso]
  | succ d ih =>
    rw [paso p,ih]
    cases k with
    | zero => simp [suma]
    | succ k =>
      simp only [Nat.succ.injEq,Nat.choose_succ_succ]
      rw [ih,add_comm]

def hasta (h : ℕ) (n : ℕ) := if n<h then 1 else 0
def banda (d l m : ℕ) := ∑ i ∈ range m, d.choose (l+i)

theorem avance (p : Odd a) (d x h : ℕ) :
    suma d x a (hasta (h+1))=suma d x a (hasta h)+d.choose h := by
  rw [←distribucion p d x h]
  unfold suma
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  dsimp only [hasta]
  split_ifs <;> omega

theorem margen (p : Odd a) (d x l m : ℕ) :
    suma d x a (hasta (l+m))=suma d x a (hasta l)+banda d l m := by
  induction m with
  | zero => simp [banda]
  | succ m ih =>
    rw [←add_assoc,avance p,ih,banda,banda,sum_range_succ,add_assoc]

end CodexBRepartoBinomial
#print axioms CodexBRepartoBinomial.hijos
#print axioms CodexBRepartoBinomial.paso
#print axioms CodexBRepartoBinomial.iguales
#print axioms CodexBRepartoBinomial.distribucion
#print axioms CodexBRepartoBinomial.margen
