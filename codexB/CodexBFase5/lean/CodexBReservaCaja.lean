import CodexBLejos
import ReservaPar

/- Codex B · Aplicación de la reserva de F4-125 y F4-126.
   El peso requerido por F4 excede el permitido por el techo. -/
namespace CodexBReservaCaja
open Salidas Reinicios CodexBVisita CodexBPrimerExceso CodexBPotencialCaja
variable {a x y z U W K v h b i j C s : ℕ}

theorem tope_peso (p : 0<U) (l : 0<b)
    (q : 2*b*(U+1)≤K*(3^(W+K)*v)) (g : Dentro b i y)
    (c : RelojPar.banda h (U+3^(W+K)*v) (iterar i y)) : peso i y<K := by
  let D := 3^(W+K)*v
  let d := 3^h*D
  change RelojPar.banda h (U+D) _ at c
  unfold RelojPar.banda at c
  have t : 3^h*(U+D+1)=3^h*(U+1)+d := by unfold d;ring
  have u : 2^h<3^h*(U+1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2≤3) h)
      (by rw [mul_add,mul_one]; exact Nat.lt_add_of_pos_left (by positivity))
  let A := iterar i y-d
  have e : iterar i y=A+d := by unfold A;omega
  have lA : 0<A := by omega
  have uA : A<3^h*(U+1) := by omega
  have hd : 3^K ∣ d := by
    unfold d D
    rw [pow_add]
    exact ⟨3^h*3^W*v,by ring⟩
  refine peso_corto g lA e hd ?_
  have z₁ := Nat.mul_lt_mul_of_pos_left uA (show 0<2*b by omega)
  have z₂ := Nat.mul_le_mul_left (3^h) q
  change 2*b*A<K*(3^h*(3^(W+K)*v))
  linarith only [z₁,z₂]

theorem prohibido (p : 0<a) (w : 11≤peso 16 a) (r : RelojPar.reserva a)
    (e : x=RelojPar.origen a K v) (l : 0<b)
    (q : 2*b*(iterar 16 a+1)≤K*(3^(peso 16 a+K)*v))
    (t : 2^j∣iterar 16 x+1) (g : Dentro b i y)
    (m : y<x) (c : iterar i y=iterar j (iterar 16 x)) : False := by
  obtain ⟨u,f⟩ := t
  obtain ⟨d,h⟩ := RelojPar.salida e
  have py := BasesPadres.positivo 16 a p
  have z : y<iterar 16 x := m.trans (RelojPar.supera (by omega) (by rwa [h]))
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le (ImparesSocio.mas_largo f z c).le
  rw [add_comm] at t
  rw [t,sumar] at c
  have o := RelojPar.estrecha f c
  rw [d] at o
  have j₁ := RelojPar.forzado py r (by rw [e,RelojPar.origen] at m;exact m) o
  have j₂ := tope_peso py l q (show Dentro b k y from fun j h=>g j (by omega)) o
  omega

theorem cota (x d : ℕ) : iterar d x≤2^d*x := by
  induction d generalizing x with
  | zero => simp [iterar]
  | succ d ih =>
    have k : T x≤2*x := by unfold T;split <;> omega
    rw [iterar,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ k)

theorem altura (p : 0<a) (w : 11≤peso 16 a) (r : RelojPar.reserva a)
    (e : x=RelojPar.origen a K v) (hc : 65536≤C)
    (q : 2*(C*x)*(iterar 16 a+1)≤K*(3^(peso 16 a+K)*v))
    (n : 2*C≤s) (t : 2^s∣iterar 16 x+1) : Activo (C*x) x := by
  have l : 0<x := by rw [e,RelojPar.origen];omega
  have xh : x≤C*x := Nat.le_mul_of_pos_left x (by omega)
  have high : C*x<iterar (16+s) x := by
    rw [sumar]
    have g := RelojPar.supera l (show 11≤peso 16 x by rw [(RelojPar.salida e).2];exact w)
    exact (Nat.mul_le_mul_left C g.le).trans_lt (CodexBCaja.supera (by omega) n t)
  obtain ⟨z,h⟩ := cruza high
  refine ⟨z,l,xh,h,?_⟩
  intro y _ m g
  obtain ⟨i,f,k⟩ := CodexBEnlaceFG.punto xh h
  obtain ⟨d,u,o⟩ := CodexBEnlaceFG.punto (m.le.trans xh) g
  have hz := CodexBPrimerExceso.mayor h
  have j := k i le_rfl
  have j' := o d le_rfl
  have c : iterar d y=iterar i x := by unfold T at f u;split_ifs at f u <;> omega
  have si : i<16+s := by
    by_contra! b
    exact high.not_ge (k _ b)
  have gi : 16≤i := by
    by_contra! b
    have a : iterar (i+1) x≤C*x := by
      exact (cota _ _).trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right
        (by decide : 0<2) (show i+1≤16 by omega)).trans hc))
    rw [CodexBVisita.paso,f] at a
    omega
  obtain ⟨j,v'⟩ := Nat.exists_eq_add_of_le gi
  rw [v',sumar] at c
  exact prohibido p w r e (by omega) q (dvd_trans (pow_dvd_pow 2 (by omega : j≤s)) t) o m c

theorem coeficiente (_p : 0<a) (w : 11≤peso 16 a) (e : x=RelojPar.origen a K v)
    (l : 0<v) (hc : 0<C) (q : 4*C*(a+32)≤K) :
    2*(C*x)*(iterar 16 a+1)≤K*(3^(peso 16 a+K)*v) := by
  let L := 3^K*v
  have g : a≤K := by
    have u := Nat.le_mul_of_pos_left (a+32) (show 0<4*C by omega)
    omega
  have u : a≤L := g.trans ((Nat.lt_pow_self (n:=K) (a:=3) (by decide)).le.trans
    (Nat.le_mul_of_pos_right _ l))
  have t : x≤2*(2^16*L) := by
    change x=a+2^16*L at e
    omega
  have y : 2^16*(iterar 16 a+1)≤3^peso 16 a*(a+32) := by
    have h : 2^(16-peso 16 a)≤2^5 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (RelojPar.altos 16 a).trans (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ 2*(C*(2*(2^16*L)))*(iterar 16 a+1) := by gcongr
    _ = 4*C*L*(2^16*(iterar 16 a+1)) := by ring
    _ ≤ 4*C*L*(3^peso 16 a*(a+32)) := Nat.mul_le_mul_left _ y
    _ = 4*C*(a+32)*(3^(peso 16 a+K)*v) := by rw [pow_add];unfold L;ring
    _ ≤ _ := Nat.mul_le_mul_right _ q

end CodexBReservaCaja

#print axioms CodexBReservaCaja.tope_peso
#print axioms CodexBReservaCaja.prohibido
#print axioms CodexBReservaCaja.altura
#print axioms CodexBReservaCaja.coeficiente
