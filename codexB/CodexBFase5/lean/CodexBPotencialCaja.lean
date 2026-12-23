import CodexBEnlaceFG
import ImparesSocio

/- Codex B · Se sigue hacia atrás una llegada en una caja de altura B.
   Escribimos cada valor como a+d con referencia positiva a. El cociente
   2Ba/d pierde al menos una unidad al invertir una entrada impar.
   Cada una de esas inversiones consume solo un trito de d. -/
namespace CodexBPotencialCaja
open Salidas CodexBVisita Reinicios Cota
variable {x y a d i j s u B K Z : ℕ}

def Dentro (B i y : ℕ) : Prop := ∀ j≤i, iterar j y≤B

/-- Los tres márgenes se transportan juntos. La cuenta de tritos restante
    es estrictamente mayor que el potencial a lo largo de la inversión. -/
theorem levanta (b : Dentro B i y) (p : 0<a) (e : iterar i y=a+d)
    (g : (x-1)*(a+1)≤2*d) (h : 3^K ∣ d) (m : 2*B*a<K*d) :
    x≤y ∧ peso i y<K := by
  induction i generalizing a d K with
  | zero =>
    rw [peso]
    have : 0<K := Nat.pos_of_mul_pos_right (by omega : 0<K*d)
    change y=a+d at e
    have z : (x-1)*2≤(x-1)*(a+1) := Nat.mul_le_mul_left _ (by omega)
    omega
  | succ i ih =>
    have r : Dentro B i y := fun j v=>b j (by omega)
    have f := b (i+1) le_rfl
    rw [e] at f
    rw [CodexBVisita.paso] at e
    rw [sumaPeso i 1,show peso 1 (iterar i y)=iterar i y%2 by simp [peso]]
    by_cases t : iterar i y%2=0
    · rw [T,ite_eq_left t] at e
      have u : iterar i y=2*a+2*d := by omega
      rw [t,add_zero]
      refine ih (a:=2*a) (d:=2*d) (K:=K) r (by omega) u ?_ (dvd_mul_of_dvd_right h 2) ?_
      · have l := Nat.mul_le_mul_left (x-1) (show 2*a+1≤2*(a+1) by omega)
        linarith only [l,g]
      · linarith only [m]
    · have v : 3*iterar i y+1=2*(a+d) := by
        rw [T,ite_eq_right t] at e
        omega
      cases K with
      | zero => simp at m
      | succ k =>
        obtain ⟨q,w⟩ := h
        rw [pow_succ',mul_assoc] at w
        let d' := 2*(3^k*q)
        let a' := (2*a-1)/3
        have u : 3*d'=2*d := by unfold d';omega
        have l : 3*a'+1=2*a := by unfold a';omega
        have j : iterar i y=a'+d' := by omega
        have z : 0<a' := by omega
        suffices x≤y ∧ peso i y<k by omega
        refine ih (a:=a') (d:=d') (K:=k) r z j ?_ ?_ ?_
        · apply Nat.le_of_mul_le_mul_left _ (show 0<3 by decide)
          have g' := congrArg (fun t=>(x-1)*t) l
          linarith only [g,g',u]
        · exact ⟨2*q,by unfold d';ring⟩
        · apply Nat.lt_of_mul_lt_mul_left (a:=3)
          have t₁ := congrArg (fun t=>2*B*t) l
          have t₂ := congrArg (fun t=>k*t) u
          linarith only [m,f,t₁,t₂,show 0≤a by omega]

theorem peso_corto (b : Dentro B i y) (p : 0<a) (e : iterar i y=a+d)
    (h : 3^K ∣ d) (m : 2*B*a<K*d) : peso i y<K :=
  (levanta (x:=1) b p e (by simp) h m).2

theorem sin_entrada (h : x+1=2^s*u) (p : 1<x) (l : 3^K ∣ x-1)
    (m : 4*B≤K*(x-1)) (g : Dentro B i y) (q : y<x) (t : iterar i y=iterar s x) : False := by
  have j := ImparesSocio.mas_largo h q t
  obtain ⟨r,k⟩ := Nat.exists_eq_add_of_le j.le
  rw [add_comm] at k
  rw [k,sumar] at t
  let W := 3^(s-Reinicios.peso s (iterar r y))
  have pw : 0<W := by unfold W;positivity
  obtain ⟨v,z⟩ := ImparesSocio.intervalo h t
  change W*x≤iterar r y at v
  change iterar r y<W*(x+1) at z
  let d := W*(x-1)
  have w : d+W=W*x := by unfold d;rw [←Nat.mul_succ,show (x-1).succ=x by omega]
  let a := iterar r y-d
  have c : iterar r y=a+d := by unfold a;omega
  have pa : 0<a := by omega
  rw [mul_add,mul_one] at z
  have u' : a<2*W := by omega
  have b : Dentro B r y := fun t e=>g t (by omega)
  have f : (x-1)*(a+1)≤2*d := by
    have l := Nat.mul_le_mul_left (x-1) (show a+1≤2*W by omega)
    unfold d
    linarith only [l]
  have hd : 3^K ∣ d := dvd_mul_of_dvd_right l W
  have o : 0<B := by have := b r le_rfl;omega
  have cm : 2*B*a<K*d := by
    have z₁ := Nat.mul_lt_mul_of_pos_left u' (show 0<2*B by omega)
    have z₂ := Nat.mul_le_mul_right W m
    unfold d
    linarith only [z₁,z₂]
  exact (levanta b pa c f hd cm).1.not_gt q

end CodexBPotencialCaja

#print axioms CodexBPotencialCaja.levanta
#print axioms CodexBPotencialCaja.sin_entrada

#print axioms CodexBPotencialCaja.peso_corto
