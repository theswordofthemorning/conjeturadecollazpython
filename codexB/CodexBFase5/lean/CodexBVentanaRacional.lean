import CodexBCapasV

/- Codex B · La ventana de potencias se puede colocar en cualquier
   intervalo racional positivo. Sólo el ajuste del bloque depende del
   intervalo. El peso anterior no cambia esa longitud. -/
namespace CodexBVentanaRacional
open CodexBVentanaPotencias CodexBDosPotencias
variable {p q r s i a b w L X Y : ℕ}

theorem encaja (u : 0<X) (v : X≤Y) :
    ∃ j, X*2^j≤Y ∧ Y<2*(X*2^j) := by
  have h : 0<Y/X := (Nat.le_div_iff_mul_le u).mpr (by simpa using v)
  let j := Nat.log 2 (Y/X)
  have t : 2^j≤Y/X := Nat.pow_log_le_self _ h.ne'
  have f : Y/X<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [Nat.div_lt_iff_lt_mul u,pow_succ] at f
  refine ⟨j,by rw [mul_comm];exact (Nat.le_div_iff_mul_le u).mp t,?_⟩
  exact f.trans_le (by ring_nf;exact le_rfl)

theorem uniforme (h : 0<L) :
    ∃ K, ∀ X Y, 0<X → X≤Y → ∃ i≤K, ∃ d,
      Y*3^i<X*2^d ∧ L*(X*2^d)<(L+1)*(Y*3^i) := by
  obtain ⟨_,f⟩ := ventana h
  obtain ⟨i,_,b,t,r⟩ := f 1 (by decide)
  let a := 1+i
  refine ⟨a*3^a,?_⟩
  intro X Y u v
  obtain ⟨j,e,g⟩ := encaja u v
  obtain ⟨n,l,z,m⟩ := salto (by positivity) t e g
  refine ⟨a*(n+1),Nat.mul_le_mul_left _ l,j+b*(n+1),?_,?_⟩
  · rw [pow_add,pow_mul,pow_mul,←mul_assoc]
    exact m
  rw [pow_add,pow_mul,pow_mul,pow_succ,pow_succ]
  calc
    _ = L*2^b*(X*2^j*(2^b)^n) := by ring
    _ < (L+1)*3^a*(Y*(3^a)^n) := by
      have hy := u.trans_le v
      exact Nat.mul_lt_mul_of_lt_of_le r z (by positivity)
    _ = _ := by ring

theorem intervalo (g : 0<q) (v : p*s<r*q) :
    ∃ K, ∀ w, q≤p*3^w → ∃ i≤K, ∃ d,
      p*3^(w+i)<q*2^d ∧ s*2^d<r*3^(w+i) := by
  have m : 0<r := Nat.pos_of_mul_pos_right (by omega : 0<r*q)
  obtain ⟨K,f⟩ := uniforme (Nat.mul_pos m g)
  refine ⟨K,?_⟩
  intro w u
  obtain ⟨i,l,d,a,t⟩ := f q (p*3^w) g u
  refine ⟨i,l,d,by rwa [pow_add,←mul_assoc],?_⟩
  have z : (r*q+1)*(p*s)≤r*q*(r*q) := by
    have e := Nat.mul_le_mul_left (r*q) (show p*s+1≤r*q by omega)
    linarith only [e,v]
  apply Nat.lt_of_mul_lt_mul_left (a:=r*q*q)
  rw [pow_add]
  by_cases w' : s=0
  · subst s;rw [zero_mul,mul_zero];positivity
  linarith only [Nat.mul_lt_mul_of_pos_right t (by omega : 0<s),
    Nat.mul_le_mul_right (3^w*3^i) z]

end CodexBVentanaRacional

#print axioms CodexBVentanaRacional.uniforme
#print axioms CodexBVentanaRacional.intervalo
