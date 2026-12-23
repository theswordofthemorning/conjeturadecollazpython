import CodexBConcentracion

/- Codex B · Un solo conjunto de palabras excepcionales. Su definición
   es independiente del tamaño futuro de la fila de Garner. -/
namespace CodexBExcepcionesMitad
open Salidas Reinicios Finset CodexBBandaPeso CodexBConcentracion
open CodexBRelojMitad CodexBRepartoDirecto CodexBResiduoTrazo CodexBPosicion
variable {n M L x w : ℕ}

def malas (n : ℕ) := (pesoAlto n ∪ pesoBajo n) ∪ (fuera n ∪ costeAlto n)

theorem margen (n : ℕ) : n*32^n≤63^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n<2
    · rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> decide
    rw [pow_succ,pow_succ]
    have p : (n+1)*32 ≤ n*63 := by omega
    exact (show (n+1)*(32^n*32)=(n+1)*32*32^n by ring).le.trans
      ((Nat.mul_le_mul_right _ p).trans
        ((show n*63*32^n=n*32^n*63 by ring).le.trans (Nat.mul_le_mul_right _ ih)))

theorem suma (n : ℕ) :
    2^n*#(fuera n ∪ costeAlto n) ≤ (112000*n+4)*2^D n := by
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
  rw [mul_add]
  apply le_trans (Nat.add_le_add (excesos n) (todos n))
  unfold D
  exact le_of_eq (by ring)

theorem cota (n : ℕ) :
    64^n*#(malas n) ≤ 112006*63^n*2^D n := by
  have q : 64^n*#(pesoAlto n ∪ pesoBajo n) ≤ 2^D n*63^n+2^D n*63^n := by
    apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
    rw [mul_add]
    exact Nat.add_le_add (altos n) (bajos n)
  have e : 64^n*#(fuera n ∪ costeAlto n)≤112004*63^n*2^D n := by
    rw [show 64=32*2 by decide,mul_pow,mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ (suma n))
    rw [←mul_assoc]
    apply Nat.mul_le_mul_right
    have p := margen n
    have t : 32^n≤63^n := Nat.pow_le_pow_left (by decide) n
    rw [mul_add,mul_comm (32^n) _,mul_assoc 112000]
    omega
  unfold malas
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
  rw [mul_add]
  exact (Nat.add_le_add q e).trans_eq (by ring)

theorem reducido (l : x<2^D n) (p : x∉malas n) (s : 0<n) :
    Bueno n (peso (D n) x) ∧ iterar (D n) x%3≠0 ∧ iterar (D n) x<3^peso (D n) x ∧
      iterar (D n) x∉CodexBColaInversa.caros n (peso (D n) x) := by
  simp only [malas,mem_union,not_or] at p
  obtain ⟨b,c⟩ := sano l p.1.1 p.1.2 p.2.1
  have u := b.1
  refine ⟨b,unidad (x:=x) (d:=D n) (w:=peso (D n) x) ⟨rfl,rfl⟩ (by omega),
    ?_,evita l b c p.2.2⟩
  simpa only [mul_one] using tamano (J:=D n) (r:=x) (b:=1) (by simpa using l)

theorem reloj (k : 0<M) (L : ℕ) :
    ∃ N, ∀ n≥N, ∀ x<2^D n, x∉malas n →
      Reloj M L n (peso (D n) x) (iterar (D n) x) := by
  obtain ⟨N,h⟩ := ventana k L
  refine ⟨N+1,?_⟩
  intro n g x l p
  obtain ⟨b,v,o,q⟩ := reducido l p (by omega)
  exact h n (by omega) _ b _ v o q

end CodexBExcepcionesMitad
#print axioms CodexBExcepcionesMitad.cota
#print axioms CodexBExcepcionesMitad.reloj
