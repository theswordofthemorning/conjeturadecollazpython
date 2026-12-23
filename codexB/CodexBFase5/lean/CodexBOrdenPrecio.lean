import CodexBPermanentePrecio

/- Codex B · El orden de fase 3 en una clase que no se repite.
   Cada elemento tiene un número finito de predecesores. -/
namespace CodexBOrdenPrecio
open Salidas Reinicios CodexBPrecioTecho CodexBPermanentePrecio
open CodexBEntrada IgualdadIdentitaria CodexBIdentidad
variable {x y z j k i l : ℕ}

def Antes (z x : ℕ) : Prop := 0<z ∧ ∃ i j, iterar i z=iterar j x ∧ Mejora x j z i

theorem clase (h : Antes z x) : Identicos z x := by
  obtain ⟨_,i,j,e,_⟩ := h
  exact (shortcut _ _).mpr ⟨i,j,e⟩

theorem sigue (e : iterar i z=iterar j x) (v : Mejora x j z i) (r : ℕ) :
    Mejora x (j+r) z (i+r) := by
  have t : 0<2^r*3^peso r (iterar j x) := by positivity
  unfold Mejora
  rw [Cota.sumaPeso,Cota.sumaPeso,e,pow_add,pow_add,pow_add,pow_add]
  rw [mul_mul_mul_comm (2^i) (2^r),mul_mul_mul_comm (2^j) (2^r)]
  rcases v with m|⟨m,q⟩
  · exact Or.inl (Nat.mul_lt_mul_of_pos_right m t)
  · exact Or.inr ⟨by rw [m],q⟩

theorem encadena (v : Mejora x j y i) (u : Mejora y i z k) : Mejora x j z k := by
  have a : 2^i*3^peso j x≤2^j*3^peso i y := by unfold Mejora at v;omega
  have b : 2^k*3^peso i y≤2^i*3^peso k z := by unfold Mejora at u;omega
  have h : (2^k*3^peso j x)*(2^i*3^peso i y) =
      2^i*3^peso j x*(2^k*3^peso i y) := by ring
  have f : (2^j*3^peso k z)*(2^i*3^peso i y) =
      2^j*3^peso i y*(2^i*3^peso k z) := by ring
  rcases v with t|⟨t,m⟩
  · left
    apply Nat.lt_of_mul_lt_mul_right (a:=2^i*3^peso i y)
    rw [h,f]
    exact Nat.mul_lt_mul_of_lt_of_le t b (by positivity)
  rcases u with r|⟨r,w⟩
  · left
    apply Nat.lt_of_mul_lt_mul_right (a:=2^i*3^peso i y)
    rw [h,f,t]
    exact Nat.mul_lt_mul_of_pos_left r (by positivity)
  refine Or.inr ⟨Nat.eq_of_mul_eq_mul_right (show 0<2^i*3^peso i y by positivity) ?_,
    w.trans m⟩
  rw [h,f,t,r]

theorem trans (u : Antes z y) (v : Antes y x) : Antes z x := by
  obtain ⟨p,k,l,e,g⟩ := u
  obtain ⟨_,i,j,f,h⟩ := v
  have a := sigue e g i
  rw [add_comm l i] at a
  refine ⟨p,k+i,j+l,?_,encadena (sigue f h l) a⟩
  rw [sumar,sumar,e,←sumar,add_comm l i,sumar,f]

theorem irrefl (u : ¬Repite x) : ¬Antes x x := by
  rintro ⟨_,i,j,e,g⟩
  have : i=j := fuga.mp u e
  subst i
  unfold Mejora at g
  omega

theorem compara (p : 0<x) (q : 0<y) (w : Identicos x y) (m : x≠y) :
    Antes x y ∨ Antes y x := by
  obtain ⟨i,j,e⟩ := (shortcut x y).mp w
  have t : Mejora y j x i ∨ Mejora x i y j := by unfold Mejora;omega
  exact t.imp (fun g=>⟨p,i,j,e,g⟩) (fun g=>⟨q,j,i,e.symm,g⟩)

theorem cota (p : 0<x) (u : ¬Repite x) :
    ∃ B, ∀ z, Antes z x → z≤B := by
  obtain ⟨B,t⟩ := CodexBPrecioOrbita.uniforme p (fuga.mp u)
  refine ⟨B,?_⟩
  rintro z ⟨_,i,j,e,g⟩
  have l : 2^i*3^peso j x≤2^j*3^peso i z := by unfold Mejora at g;omega
  have a := BasesPadres.cota i z
  rw [e] at a
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^i*3^peso j x by positivity)
  linarith only [Nat.mul_le_mul_right z l,Nat.mul_le_mul_left (2^j) a,
    Nat.mul_le_mul_left (2^i) (t j)]

end CodexBOrdenPrecio

#print axioms CodexBOrdenPrecio.trans
#print axioms CodexBOrdenPrecio.irrefl
#print axioms CodexBOrdenPrecio.compara
#print axioms CodexBOrdenPrecio.cota
