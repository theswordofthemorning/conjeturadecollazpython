import BandasLibres
import ReservaSigno

/- Codex B. De una reserva que sobrevive a toda precisión a enteros
   arbitrariamente tardíos para cualquier pareja de relojes acotados. -/
namespace CodexBRelojes
open Salidas Reinicios PrecioLibre

theorem aditivo (d y : Nat) :
    2^d*iterar d y < 3^peso d y*y+3^d := by
  induction d generalizing y with
  | zero => simp [iterar,peso]
  | succ d ih =>
    have prev := Nat.mul_lt_mul_of_pos_left (ih (T y)) (by decide : 0<2)
    rw [←Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm 2 (3^peso d (T y))] at prev
    rw [iterar,peso,@Nat.pow_succ' 2 d,@Nat.pow_succ' 3 d]
    rcases Nat.mod_two_eq_zero_or_one y with a | a
    · rw [a,Nat.zero_add]
      rw [show 2*T y=y by unfold T; split <;> omega] at prev
      omega
    rw [a,Nat.add_comm 1,Nat.pow_succ 3 (peso d (T y)),Nat.mul_assoc (3^peso d (T y)) 3 y]
    rw [show 2*T y=3*y+1 by unfold T; split <;> omega,
      Nat.mul_add (3^peso d (T y)),Nat.mul_one] at prev
    have l := Nat.pow_le_pow_right (by decide : 0<3) (UltimoImpar.tope d (T y))
    omega

theorem precioDeCita {j d x y : Nat} (h : y<x) (g : 2^j*3^d≤x)
    (e : iterar d y=iterar j x) : precio j (peso j x) d (peso d y) x y := by
  refine ⟨?_,fun _ => h⟩
  apply Nat.le_of_not_gt
  intro malo
  have m := Nat.mul_le_mul_right x malo
  rw [Nat.succ_mul] at m
  have t:=Nat.mul_le_mul_left (2^d) (GiroMinimo.piso j x)
  have a:=Nat.mul_lt_mul_of_pos_left (aditivo d y) (Nat.two_pow_pos j)
  rw [e,Nat.mul_left_comm (2^j) (2^d),Nat.mul_add,← Nat.mul_assoc (2^j) (3^peso d y)] at a
  rw [←Nat.mul_assoc (2^d) (3^peso j x)] at t
  have k:=Nat.mul_le_mul_left (2^j*3^peso d y) (Nat.le_of_lt h)
  omega

def tarda (B x : Nat) := ∀ i≤B, ∀ d≤B, ∀ y<x, iterar d y ≠ iterar i x

theorem sinCita {N B x u : Nat} (h : B≤N) (l : B≤u) (g : 2^B*3^B≤x)
    (a : BandasLibres.libre N (peso N x) u x (iterar N x)) : tarda B x := by
  intro i hi d hd y hy e
  have precio0:=precioDeCita hy (Nat.le_trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hi) (Nat.pow_le_pow_right (by decide) hd)) g) e
  have p : pase i (peso i x) u x (iterar i x) :=
    ⟨d,y,e,Nat.le_trans (UltimoImpar.tope _ _) (by omega),precio0⟩
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le (show i≤N by omega)
  apply a 0 _ (show BandasLibres.banda 0 (iterar (i+m) x) (iterar (i+m) x) by
    exact ⟨1,by decide,by decide,by simp⟩)
  rw [Nat.add_zero,IntervaloVisita.suma,sumar]
  exact PrecioLibre.sigue p m

theorem unos {B Z : Nat} (h : ReservaSigno.lee Z (List.replicate B 1)) :
    peso B Z=B := by
  induction B generalizing Z with
  | zero => rfl
  | succ B ih =>
    rw [List.replicate_succ,ReservaSigno.lee] at h
    rw [peso,h.1,ih h.2,Nat.add_comm]

#print axioms aditivo
#print axioms precioDeCita
#print axioms sinCita
#print axioms unos

theorem prolongar {J u X : Nat} (a : BandasLibres.libre J (peso J X) u X (iterar J X))
    (s : 2^J<3^peso J X) (B : Nat) (l : B≤u) :
    ∃ b<2^B, ∀ t, 1≤t →
      tarda B (X+2^J*3^u*(b+2^B*t)) := by
  have letras : ∀ b ∈ List.replicate B (1:Nat), b<2 := by
    intro b h
    have r:=(List.mem_replicate.mp h).2
    omega
  have imp : 3^u%2=1 := by
    simpa using ReservaSigno.multiplicar 1 u (by decide)
  obtain ⟨b,e,f⟩:=ReservaSigno.casilla (j:=J) (x:=X) imp _ letras
  rw [List.length_replicate] at e f
  refine ⟨b,e,?_⟩
  intro t ht
  let q:=b+2^B*t
  let y:=X+2^J*3^u*q
  have alto : 2^B*3^B≤y := by
    have base : 3^B≤2^J*3^u := by
      have e1:=Nat.pow_le_pow_right (by decide : 0<3) l
      have e2:=Nat.mul_le_mul_right (3^u) (Nat.two_pow_pos J)
      rw [Nat.one_mul] at e2
      exact Nat.le_trans e1 e2
    have ext : 2^B≤q := by
      have h:=Nat.mul_le_mul_left (2^B) ht
      rw [Nat.mul_one] at h
      unfold q
      omega
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul base ext) (Nat.le_add_left _ _)
  obtain ⟨eq,hp⟩:=alzar J X (3^u*q)
  have p : peso J y=peso J X := by unfold y; rw [Nat.mul_assoc,hp]
  have z : iterar J y=iterar J X+3^(peso J X+u)*q := by
    unfold y
    rw [Nat.mul_assoc,eq,Nat.pow_add,Nat.mul_assoc]
  have a' : BandasLibres.libre J (peso J y) u y (iterar J y) := by
    rw [p,z]
    unfold y
    rw [Nat.mul_assoc]
    exact BandasLibres.traslada a q
  have u0 : peso B (iterar J y)=B := unos (f t)
  apply sinCita (N:=J+B) (by omega) l alto
  rw [IntervaloVisita.suma,sumar,u0]
  exact BandasLibres.unos a' (p.symm ▸ s) u0

/-- Se pide una columna apta a cada nivel. Puede cambiar al crecer B. -/
def reserva (J f X : Nat) : Prop :=
  ∀ B, ∃ v<3^B,
    let x:=X+2^J*3^f*v
    BandasLibres.libre J (peso J x) (f+B) x (iterar J x)

theorem sinCota {J f X : Nat} (s : 2^J<3^peso J X) (a : reserva J f X) (B : Nat) :
    ∃ r<6^B, ∀ t, 1≤t → tarda B (X+2^J*3^f*(r+6^B*t)) := by
  obtain ⟨v,hv,h⟩:=a B
  let x:=X+2^J*3^f*v
  have p : peso J x=peso J X := by
    unfold x
    rw [Nat.mul_assoc,(alzar J X _).2]
  obtain ⟨b,hb,g⟩:=prolongar (X:=x) h (p.symm ▸ s) B (by omega)
  refine ⟨v+3^B*b,?_,?_⟩
  · have t:=Nat.mul_le_mul_left (3^B) hb
    rw [Nat.mul_succ] at t
    rw [show 6^B=3^B*2^B by rw [←Nat.mul_pow]]
    omega
  intro t ht
  have eq : X+2^J*3^f*(v+3^B*b+6^B*t)=
      x+2^J*3^(f+B)*(b+2^B*t) := by
    unfold x
    rw [show 6^B=3^B*2^B by rw [←Nat.mul_pow],Nat.pow_add]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eq]
  exact g t ht

#print axioms prolongar
#print axioms sinCota
end CodexBRelojes
