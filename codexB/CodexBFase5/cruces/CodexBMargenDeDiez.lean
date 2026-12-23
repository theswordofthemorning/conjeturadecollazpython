import CodexBOnceCruces

/- Codex B · El margen 3/2 de los padres con los primeros 16
   pasos impares sigue bastando después de diez cambios de nombre. -/
namespace CodexBMargenDeDiez
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBArranque (Padre P traslada)
open CodexBNudoDeV (En origen)
open CodexBUltimoBrazo (V)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBCadenasDeVeintisiete (pasa PadreW)
open CodexBOnceCruces (suelo)
open CodexBVeintiochoNecesario (muy_alto)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {y x n d j : ℕ} {r : PadreW} {L : List PadreW}
set_option maxHeartbeats 1400000

def alta (n d y : ℕ) := ∀ i, 0 < i → i≤d →
    962^n*(3*y)≤1000^n*(2*iterar i y)
def arriba (d y : ℕ) := ∀ i, 0 < i → i≤d → y < iterar i y

theorem sigue (p : Cruce y x) (l : 0<j) : iterar (27+j) y=iterar j x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [show 27+i.succ=28+i by omega,sumar,p.cita,iterar]

theorem triple (p : Cruce y x) (w : peso 16 y=16) : alta 0 27 y := by
  intro i a b
  rw [pow_zero,pow_zero,one_mul,one_mul]
  by_cases l : i≤24
  · exact muy_alto a l w
  have uno (a : ℕ) : iterar 1 a=T a := by rw [iterar,iterar]
  have c := suelo p
  have e := p.vertice
  have t : T (iterar 26 y)=V x := by rw [←e,show 27=26+1 by rfl,sumar,uno]
  rw [T,V] at t
  have u : iterar 26 y=2*(3*x+1) := by split_ifs at t <;> omega
  have v : T (iterar 25 y)=iterar 26 y := by
    rw [show 26=25+1 by rfl,sumar,uno]
  rw [T] at v
  rw [V] at e
  interval_cases i <;> split_ifs at v <;> omega

theorem une (p : Cruce y x) (w : peso 16 y=16) (a : alta n d x) :
    alta (n+1) (27+d) y := by
  intro i l b
  rcases le_or_gt i 27 with f|f
  · have t := triple p w i l f
    simp only [pow_zero,one_mul] at t
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) t
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le f.le
  have t := a j (by omega) (by omega)
  have v := suelo p
  rw [e,sigue p (by omega),pow_succ',pow_succ',mul_assoc,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left 1000 t)
  rw [mul_left_comm,mul_left_comm 1000]
  exact Nat.mul_le_mul_left _ (by omega)

theorem propaga (n : ℕ) (h : peso 16 r.val=16) (b : En r.val y)
    (a : pasa (List.replicate n r ++ L) y x)
    (u : ∀ z, En r.val z → pasa L z x → alta 0 d z) : alta n (27*n+d) y := by
  induction n generalizing y with
  | zero => simpa using u y b (by simpa using a)
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,pasa] at a
    obtain ⟨z,e,f,t⟩ := a
    rw [show 27*(n+1)+d=27+(27*n+d) by omega]
    exact une f (by rw [origen b,traslada _ le_rfl,h]) (ih e t)

theorem diez (h : peso 16 r.val=16) (p : pasa (List.replicate 10 r ++ L) y x)
    (u : ∀ z, En r.val z → pasa L z x → alta 0 d z) : arriba (270+d) y := by
  rw [show 10=9+1 by rfl,List.replicate_succ,List.cons_append,pasa] at p
  obtain ⟨z,e,f,t⟩ := p
  have g := propaga 9 h e t u
  intro i a b
  rcases le_or_gt i 27 with v|v
  · exact f.sigue_alto i a (by omega)
  obtain ⟨j,c⟩ := Nat.exists_eq_add_of_le v.le
  have := g j (by omega) (by omega)
  have := suelo f
  rw [c,sigue f (by omega)]
  omega

end CodexBMargenDeDiez
#print axioms CodexBMargenDeDiez.triple
#print axioms CodexBMargenDeDiez.propaga
#print axioms CodexBMargenDeDiez.diez
