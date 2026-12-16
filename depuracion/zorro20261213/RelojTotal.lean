/- Fecha exacta de la bifurcación asociada al destino x_(3n+2).
   Los índices con r+b≤2 ya la alcanzan por bajadas en fecha cero. -/
import ReinicioTotal
namespace RelojTotal
open Salidas VecinasPrefijo TerminalesHuella RetornoElegido
open RegresoTotal TramoGeneral RelojFuente BifurcacionGiroY

variable {a l p j r b u s n t H d : Nat}

def contacto (p r b : Nat) := if r+b≤2 then 0 else 2*p+(r+b-2)

theorem corta (v : Bloque a j r b) (q : r+b<2) :
    (r=0 ∧ b=0 ∧ a=36*j+8) ∨ (r=1 ∧ b=0 ∧ a=24*j+5) ∨ (r=0 ∧ b=1 ∧ a=12*j+2) := by
  obtain ⟨_,_,u,k,_,g⟩ := v
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> omega

theorem larga (v : Bloque a j r b) (w : r+b=d+2) :
    j=3*(j/3)+2 ∧ Entrada a (j/3) d ∧
    (b=0 ∧ iterar d a=16*j+3 ∨ b=1 ∧ iterar d a=8*j+1) := by
  obtain ⟨y,q,u,k,o,g⟩ := v
  have h := TerminalesHuella.tres (n:=r) (u:=u) (by omega)
  rw [w,Nat.pow_add,Nat.mul_comm (3^d),Nat.mul_assoc] at g
  have x : 3^d*u=4*j+1 := by omega
  have j2 : j=3*(j/3)+2 := by
    have e := x
    rw [show u=3*(u/3) by omega,Nat.mul_left_comm] at e
    omega
  refine ⟨j2,?_,?_⟩
  · refine ⟨2^d*(2*u)-1,u,?_,?_,o,by omega⟩
    · rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
      · rw [show r=d+2 by omega,Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc] at k
        rw [Nat.mul_left_comm]
        omega
      rw [show r=d+1 by omega,Nat.pow_succ,Nat.mul_assoc] at k
      omega
    have := Nat.mul_pos (Nat.two_pow_pos d) (by omega : 0<2*u)
    omega
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rw [show r=d+2 by omega,Nat.pow_add,Nat.mul_assoc] at k
    have z := Triangulo.racha d a _ k
    rw [Nat.mul_left_comm] at z
    omega
  rw [show r=d+1 by omega,Nat.pow_succ,Nat.mul_assoc] at k
  have z := Triangulo.racha d a _ k
  rw [Nat.mul_left_comm] at z
  omega

theorem inmediata (v : Bloque a (3*n+2) r b) (q : r+b≤2) :
    Ruta a (24*n+17) := by
  by_cases u : r+b=2
  · have z := (larga v (d:=0) u).2.1
    rw [show (3*n+2)/3=n by omega] at z
    exact alcanza z
  have x : Ruta (48*n+35) (24*n+17) := by
    rw [show 48*n+35=2*(24*n+17)+1 by omega]; exact uno (vertical n)
  have y : Ruta (72*n+53) (24*n+17) :=
    unir (uno (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))) x
  rcases corta v (by omega) with ⟨_,_,z⟩|⟨_,_,z⟩|⟨_,_,z⟩
  · exact unir (uno (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))) y
  · rwa [show a=72*n+53 by omega]
  exact uno (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))

theorem exacto (u : Inicio l a p) (v : Bloque a (3*n+2) r b) :
    Toca H (9*l+2) (24*n+17) ↔ contacto p r b≤H := by
  have objetivo : QuitarCuatro.Meta (24*n+17) := Or.inr ⟨by omega,by omega⟩
  unfold contacto
  split
  next h =>
    exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨0,Nat.zero_le _,
      (QuitarCuatro.inicial objetivo u).mpr (inmediata v h)⟩⟩
  next h =>
    let d := r+b-2
    have k : 0<d := by unfold d;omega
    have t := (larga v (show r+b=d+2 by unfold d;omega)).2.1
    rw [show (3*n+2)/3=n by omega] at t
    have z : ∀ i, i<d → ¬Ruta (iterar i a) (24*n+17) := by
      intro i g
      have w := RelojFuente.fecha t (show i≤d by omega)
      rw [show d-i=d-i-1+1 by omega] at w
      exact RelojFuente.antes w
    constructor
    · rintro ⟨i,r',o⟩
      by_cases m : i≤2*p
      · have y := (QuitarCuatro.inicial objetivo u).mp (unir (QuitarCuatro.prefijo u m) o)
        exact False.elim (z 0 k y)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*p≤i by omega)
      rw [sumar,(previo u).1] at o
      have : d≤j := Nat.le_of_not_gt (fun g => z j g o)
      unfold d at this;omega
    intro r'
    refine ⟨2*p+d,r',?_⟩
    rw [sumar,(previo u).1]
    have o := RelojFuente.fecha t (Nat.le_refl d)
    rw [Nat.sub_self] at o
    exact alcanza o

end RelojTotal
#print axioms RelojTotal.corta
#print axioms RelojTotal.larga
#print axioms RelojTotal.inmediata
#print axioms RelojTotal.exacto
