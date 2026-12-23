import CodexBPodaRecord

/- Codex B · Al estabilizarse el árbol, el orden usual de las
   entradas copiadas coincide con Mejora en el centro. -/
namespace CodexBOrdenPoda
open Salidas Reinicios CodexBArbolCima CodexBTraslado CodexBPesoArbol
open CodexBPodaRecord CodexBPrecioTecho
variable {b i j x y u v t W K : ℕ}

theorem escala (l : peso i x≤W) (h : W≤K) :
    paso K i x=paso W i x*3^(K-W) := by
  unfold CodexBTraslado.paso
  rw [mul_assoc,←pow_add,show W-peso i x+(K-W)=K-peso i x by omega]

theorem precio (l : peso i x≤W) (r : peso j y≤W) :
    Mejora x i y j ↔ paso W j y<paso W i x ∨ (paso W j y=paso W i x ∧ y<x) := by
  let c := 3^peso i x * 3^peso j y
  have f : 0<c := by unfold c;positivity
  have g : 0<3^W := by positivity
  have a : paso W j y*c=(2^j*3^peso i x)*3^W := by
    unfold c CodexBTraslado.paso
    rw [show 3^W=3^(W-peso j y)*3^peso j y by rw [←pow_add,Nat.sub_add_cancel r]]
    ring
  have d : paso W i x*c=(2^i*3^peso j y)*3^W := by
    unfold c CodexBTraslado.paso
    rw [show 3^W=3^(W-peso i x)*3^peso i x by rw [←pow_add,Nat.sub_add_cancel l]]
    ring
  conv => rhs; rw [←Nat.mul_lt_mul_right f,←Nat.mul_left_inj f.ne',a,d,
    Nat.mul_lt_mul_right g,Nat.mul_left_inj g.ne']
  rfl

theorem compara (h : W≤K) (p : b<3^(K-W)*t)
    (l : peso i x≤W) (r : peso j y≤W) (u : 0<x) (ux : x≤b+1)
    (v : 0<y) (vy : y≤b+1) :
    y+paso K j y*t < x+paso K i x*t ↔ Mejora x i y j := by
  rw [precio l r,escala l h,escala r h,mul_assoc,mul_assoc]
  rcases lt_trichotomy (paso W j y) (paso W i x) with q|q|q
  · have a := Nat.mul_le_mul_right (3^(K-W)*t) q
    rw [Nat.succ_mul] at a
    omega
  · rw [q];simp
  have a := Nat.mul_le_mul_right (3^(K-W)*t) q
  rw [Nat.succ_mul] at a
  omega

theorem arbol (a : Acota b W) (h : W≤K) (p : b<3^(K-W)*t)
    (e : Llega b i x) (d : Llega b j y) :
    y+paso K j y*t < x+paso K i x*t ↔ Mejora x i y j :=
  compara h p (a e) (a d) (pos (fin e)) (tope (fin e)) (pos (fin d)) (tope (fin d))

end CodexBOrdenPoda

#print axioms CodexBOrdenPoda.precio
#print axioms CodexBOrdenPoda.arbol
