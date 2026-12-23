import CodexBReservaPrecio
import ReflejoUnos

/- Codex B · El desplazamiento reflejado de F4-297 llega a 1
   en a lo sumo cuatro veces su número de pasos pares. -/
namespace CodexBReflejoReloj
open Salidas Reinicios ReflejoUnos
open UltimoImpar (F seguir imp)
variable {x y z m n k s h i d v : ℕ}

theorem uno (i : ℕ) : vuelve i 0 1 := by
  induction i with
  | zero => simp [vuelve,seguir,imp]
  | succ i ih => exact (paso i 0 1).mpr ⟨0,by decide,ih⟩

theorem impar (p : m%2=1) (q : 1<m) : 2*m^3≤(F m)^3 := by
  have c : 4*m≤3*F m := by unfold F;split <;> omega
  have l := Nat.pow_le_pow_left c 3
  rw [mul_pow,mul_pow] at l
  omega

theorem cuenta (p : vuelve s h m) (g : i≤s) (t : ¬vuelve i h m) :
    2^i*m^3≤2^(4*h) := by
  induction i generalizing s h m with
  | zero =>
    have u := Nat.pow_le_pow_left (rango p).2.1 3
    rw [←pow_mul] at u
    rw [pow_zero,one_mul]
    exact u.trans (Nat.pow_le_pow_right (by decide) (by omega))
  | succ i ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    obtain ⟨u,e,r⟩ := (paso j h m).mp p
    have q : 1<m := by
      obtain ⟨a,_,f⟩ := rango p
      by_contra! l
      have k : m=1 := by omega
      rw [f k,k] at t
      exact t (uno _)
    have b := ih r (by omega) (fun z=>t ((paso i h m).mpr ⟨u,e,z⟩))
    rcases Nat.mod_two_eq_zero_or_one m with w|w
    · have z : m=2*F m := by unfold F;split <;> omega
      have f : h=u+1 := by omega
      rw [pow_succ,f,show 4*(u+1)=4*u+4 by omega,pow_add]
      conv => lhs;rw [z,mul_pow]
      linarith only [b]
    have f : h=u := by omega
    rw [f,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (impar w q)).trans b

theorem pronto (p : vuelve s h m) (g : i≤s) (l : 4*h≤i) :
    vuelve i h m := by
  by_contra t
  have b := cuenta p g t
  have u : 1<m := by
    obtain ⟨a,_,f⟩ := rango p
    by_contra! w
    have e : m=1 := by omega
    rw [f e,e] at t
    exact t (uno _)
  have a : 1<m^3 := by exact one_lt_pow₀ u (by decide)
  have k := Nat.pow_le_pow_right (by decide : 0<2) l
  have hq := Nat.mul_lt_mul_of_pos_left a (show 0<2^i by positivity)
  omega

theorem refleja (p : y+1=2^s*v) (t : z+m=3^h*(y+1)) :
    (iterar s z=iterar s y ∧ h+peso s z=s) ↔ vuelve s h m := by
  induction s generalizing y z h m v with
  | zero =>
    simp only [iterar,peso,add_zero,vuelve,seguir,imp,List.length_nil]
    constructor
    · rintro ⟨rfl,rfl⟩
      simp at t
      exact ⟨t,rfl⟩
    rintro ⟨rfl,rfl⟩
    simp at t
    exact ⟨t,rfl⟩
  | succ s ih =>
    have q : y%2=1 := by rw [pow_succ',mul_assoc] at p;omega
    have a : T y+1=2^s*(3*v) := by
      have l : 2*(T y+1)=3*(y+1) := by unfold T;split <;> omega
      rw [p,pow_succ',mul_assoc,mul_left_comm 3] at l
      rw [mul_left_comm]
      omega
    obtain ⟨r,w⟩ := avance q t
    rw [ReflejoUnos.paso,iterar,iterar,peso]
    constructor
    · rintro ⟨b,c⟩
      have l := Cota.tope s (T z)
      -- La ecuación del peso fuerza al menos un par disponible si z es par.
      let k := h+m%2-1
      have f : k+1=h+m%2 := by unfold k;omega
      exact ⟨k,f,(ih a (w k f)).mp ⟨b,by omega⟩⟩
    rintro ⟨k,f,b⟩
    obtain ⟨d,l⟩ := (ih a (w k f)).mpr b
    exact ⟨d,by omega⟩

theorem acorta (p : y+1=2^s*v) (c : iterar s z=iterar s y)
    (g : i≤s) (l : 4*(s-peso s z)≤i) : iterar i z=iterar i y := by
  let h := s-peso s z
  obtain ⟨_,b⟩ := RelojPar.estrecha p c
  let m := 3^h*(y+1)-z
  have t : z+m=3^h*(y+1) := Nat.add_sub_of_le b.le
  have w := (refleja p t).mp ⟨c,Nat.sub_add_cancel (Cota.tope s z)⟩
  obtain ⟨r,f⟩ := dvd_trans (pow_dvd_pow 2 g) (show 2^s∣y+1 from ⟨_,p⟩)
  exact ((refleja f t).mpr (pronto w g l)).1

end CodexBReflejoReloj

#print axioms CodexBReflejoReloj.cuenta
#print axioms CodexBReflejoReloj.pronto
#print axioms CodexBReflejoReloj.refleja
#print axioms CodexBReflejoReloj.acorta
