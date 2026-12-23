import CodexBIndicioEnDosFechas

/- Codex B · Si una órbita positiva está acotada, cada impar
   aporta una corrección mínima. A la larga la potencia de dos
   supera al doble de la potencia de tres en todos los cortes. -/
namespace CodexBPesoDeUnaOrbitaAcotada
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBEntrada (Repite)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x i n M : ℕ}
set_option maxHeartbeats 1550000

def Acotada (x M : ℕ) := ∀ i, iterar i x≤M

theorem acota (r : Repite x) : ∃ M, Acotada x M := by
  obtain ⟨d,k,h⟩ := r
  obtain ⟨m,t⟩ := ((Set.finite_Iic (d+k)).image (fun j=>iterar j x)).bddAbove
  have r₀ : ∀ j, iterar (j+(k+1)) (iterar d x) = iterar j (iterar d x) := by
    intro j
    rw [add_comm,sumar,h]
  refine ⟨m,fun i=>?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i (d+k) with u|u
    · exact t ⟨i,u,rfl⟩
    let j := i-d-(k+1)
    rw [show i=d+(j+(k+1)) by unfold j;omega,sumar,r₀,←sumar]
    exact ih _ (by unfold j;omega)

theorem aporte (y : ℕ) : 2*T y=3^(y%2)*y+y%2 := by
  rw [T]
  split
  next t => rw [t,pow_zero];omega
  next t => rw [show y%2=1 by omega,pow_one];omega

theorem suma (u : Acotada x M) (n : ℕ) :
    (3*M+peso n x)*(3^peso n x*x)≤3*M*(2^n*iterar n x) := by
  induction n with
  | zero => simp [peso,iterar]
  | succ i ih =>
    let y := iterar i x
    have f : 3^(y%2)≤3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<3) (by omega : y%2≤1)
    have g := (BasesPadres.cota i x).trans (Nat.mul_le_mul_left _ (u i))
    have b := Nat.mul_le_mul f g
    rw [Cota.sumaPeso,show peso 1 (iterar i x) = y%2 by simp [y,peso],pow_add,
      pow_succ,mul_assoc (2^i),CodexBVisita.paso,aporte]
    change _ ≤ 3*M*(2^i*(3^(y%2)*y+y%2))
    calc
      _ = 3^(y%2)*((3*M+peso i x)*(3^peso i x*x))+
          y%2*(3^(y%2)*(3^peso i x*x)) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ b)
      _ = _ := by unfold y;ring

theorem domina (p : 0<x) (u : Acotada x M) (l : 12*M*M < i) :
    2*3^peso i x≤2^i := by
  by_contra! h
  have g : 0<M := p.trans_le (by simpa only [iterar] using u 0)
  have a : peso i x < 6*M*M := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^peso i x)
    calc
      _ ≤ (3*M+peso i x)*(3^peso i x*x) := Nat.mul_le_mul
        (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ p)
      _ ≤ _ := suma u i
      _ ≤ 3*M*(2^i*M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (u _))
      _ < 3*M*(2*3^peso i x*M) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h g)
        (by positivity)
      _ = _ := by ring
  have v : 2*3^peso i x≤2^(2*peso i x+1) := by
    rw [pow_succ',pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  exact h.not_ge (v.trans (Nat.pow_le_pow_right (by decide) (by
    rw [show 12*M*M=2*(6*M*M) by ring] at l
    omega)))

end CodexBPesoDeUnaOrbitaAcotada
#print axioms CodexBPesoDeUnaOrbitaAcotada.acota
#print axioms CodexBPesoDeUnaOrbitaAcotada.aporte
#print axioms CodexBPesoDeUnaOrbitaAcotada.suma
#print axioms CodexBPesoDeUnaOrbitaAcotada.domina
