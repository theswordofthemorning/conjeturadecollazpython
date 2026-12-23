import CodexBBandaPeso

/- Codex B · Ninguna uniformidad de los destinos reales. Una vez
   controlado el exceso, todos los orígenes que recaen en un destino
   con el mismo peso ocupan un solo intervalo corto. -/
namespace CodexBConcentracion
open Salidas Reinicios Finset CodexBRepartoDirecto CodexBColaInversa
open CodexBRelojMitad CodexBBandaPeso
variable {n w x y z : ℕ}

def fuentes (n w y : ℕ) :=
  (range (2^D n)).filter fun x=>peso (D n) x=w ∧ iterar (D n) x=y ∧
    exceso (D n) x≤2^D n*2^n

def grupo (n w : ℕ) := (caros n w).biUnion fun y=>fuentes n w y
def pesos (n : ℕ) := (range (D n+1)).filter fun w=>11184*n≤w ∧ w≤11216*n
def costeAlto (n : ℕ) := (pesos n).biUnion (grupo n)

theorem cabe (a : Bueno n w) : 3^w ≤ 2^D n := by
  calc
    _ ≤ 3^(11216*n) := Nat.pow_le_pow_right (by decide) a.2
    _ ≤ _ := by
      rw [D,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide +kernel) _

theorem acota (v : x∈fuentes n w y) (q : z∈fuentes n w y) :
    3^w*x≤3^w*z+2^D n*2^n := by
  obtain ⟨_,a,b,_⟩ := mem_filter.mp v
  obtain ⟨_,e,f,g⟩ := mem_filter.mp q
  have u := entera (D n) x
  have r := entera (D n) z
  rw [a,b] at u
  rw [e,f] at r
  omega

theorem intervalo (a : Bueno n w) (y : ℕ) :
    #(fuentes n w y)*3^w ≤ 2*(2^D n*2^n) := by
  rcases (fuentes n w y).eq_empty_or_nonempty with u|u
  · simp [u]
  let z := (fuentes n w y).min' u
  let t := 2^D n*2^n
  have inc : fuentes n w y ⊆ Icc z (z+t/3^w) := by
    intro x v
    have l : z≤x := min'_le _ _ v
    have h := acota v (min'_mem _ u)
    have e : x-z≤t/3^w := by
      rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,Nat.mul_sub]
      exact Nat.sub_le_iff_le_add.mpr (by rw [add_comm];exact h)
    exact mem_Icc.mpr ⟨l,by omega⟩
  have f := card_le_card inc
  rw [Nat.card_Icc] at f
  have q : #(fuentes n w y)≤t/3^w+1 := by
    simpa only [add_assoc,Nat.add_sub_cancel_left] using f
  have k := (cabe a).trans (Nat.le_mul_of_pos_right (2^D n) (by positivity : 0<2^n))
  calc
    _ ≤ (t/3^w+1)*3^w := Nat.mul_le_mul_right _ q
    _ ≤ _ := by
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self t (3^w)
      unfold t at *
      omega

theorem uno (a : Bueno n w) : 2^n*#(grupo n w) ≤ 4*2^D n := by
  have q := pocos (show 7*(1597*n)≤w by unfold Bueno at a;omega)
  have h : #(grupo n w)*3^w ≤ #(caros n w)*(2*(2^D n*2^n)) := by
    apply le_trans (Nat.mul_le_mul_right _ (card_biUnion_le (s:=caros n w) (t:=fuentes n w)))
    rw [sum_mul]
    apply le_trans (sum_le_sum (fun y _=>intervalo a y))
    rw [sum_const,smul_eq_mul]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^n*3^w)
  calc
    _ = 4^n*(#(grupo n w)*3^w) := by rw [show 4=2*2 by decide,mul_pow];ring
    _ ≤ 4^n*(#(caros n w)*(2*(2^D n*2^n))) := Nat.mul_le_mul_left _ h
    _ = (4^n*#(caros n w))*(2*(2^D n*2^n)) := by ring
    _ ≤ (2*3^w)*(2*(2^D n*2^n)) := Nat.mul_le_mul_right _ q
    _ = _ := by ring

theorem todos (n : ℕ) : 2^n*#(costeAlto n) ≤ (D n+1)*(4*2^D n) := by
  have b : #(pesos n) ≤ D n+1 := (card_filter_le _ _).trans (card_range _).le
  apply le_trans (Nat.mul_le_mul_left _ (card_biUnion_le (s:=pesos n) (t:=grupo n)))
  rw [mul_sum]
  have aux (w : ℕ) (l : w∈pesos n) : Bueno n w := by
    unfold pesos at l
    exact (mem_filter.mp l).2
  apply le_trans (sum_le_sum (fun w l=>uno (aux w l)))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ b

theorem evita (v : x<2^D n) (a : Bueno n (peso (D n) x))
    (q : exceso (D n) x≤2^D n*2^n) (t : x∉costeAlto n) :
    iterar (D n) x∉caros n (peso (D n) x) := by
  intro u
  exact t (mem_biUnion.mpr ⟨peso (D n) x,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (CodexBTrazo.cota _ _)),a⟩,
    mem_biUnion.mpr ⟨_,u,mem_filter.mpr ⟨mem_range.mpr v,rfl,rfl,q⟩⟩⟩)

end CodexBConcentracion
#print axioms CodexBConcentracion.intervalo
#print axioms CodexBConcentracion.uno
#print axioms CodexBConcentracion.todos
