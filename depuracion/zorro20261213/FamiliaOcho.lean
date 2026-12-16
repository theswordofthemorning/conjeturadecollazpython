/- Un desplazamiento explícito que conserva la obstrucción de 88.
   La cota de longitud se impone sólo a los orígenes más baratos. -/
import ProyeccionOcho
import SieteHuella
namespace FamiliaOcho
open Salidas HuellaPrefijo RaicesGrafo TresUnos VecinasPrefijo VentanasHuella

def Cabe (J L : Nat) := 3^(L+1)*3^J*72<4^(L+1)*2^J

theorem largo {J L a j n m : Nat} (h : Cabe J L)
    (p : j≤J) (g : 0<a) (c : a+1≤72*(m-1)) (w : Camino (iterar j a) n m) : n≤L := by
  apply Nat.le_of_not_lt
  intro r
  have v := acortar (alto p g w) r
  have t := Nat.mul_le_mul_left (3^(L+1)*3^J) c
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at v
  rw [← Nat.mul_assoc _ 72] at t
  exact Nat.not_lt_of_ge (Nat.le_trans v t) (Nat.mul_lt_mul_of_pos_right h (by omega))

theorem minimo {l a J L d : Nat} (h : Cabe J L) (f : 4∣d)
    (u : 3^(J+4+L)∣d) (p : Lado l a) (q : Huella J a (88+d)) : 8*(88+d)≤9*l+2 := by
  obtain ⟨r,v⟩ := u
  have z : d%9=0 := by
    rw [show J+4+L=2+(J+2+L) by omega,Nat.pow_add,Nat.mul_assoc] at v
    omega
  obtain ⟨j,t,n,b,w,e⟩ := q
  have y : b=88+d := by have := InversaHuellas.ultimo.mp e; unfold InversaHuellas.Inicio at this; omega
  subst b
  apply Nat.le_of_not_lt
  intro k
  have l' : n≤L := largo h t (by unfold Lado at p; omega) (by unfold Lado at p; omega) w
  have x := (VeinticincoOrigenes.escala j a).1
  have g : 3^(peso j a+4+n)∣d := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : peso j a+4+n≤J+4+L)) ⟨r,v⟩
  exact Nat.not_lt_of_ge (ProyeccionOcho.necesario p w f g) k

theorem exacto {d : Nat} (g : 9∣d) (J : Nat) :
    ∃ l, 9*l+2=8*(88+d) ∧ Huella J (9*l+2) (88+d) := by
  obtain ⟨t,rfl⟩ := g
  have u : 9*(78+8*t)+2=8*(88+9*t) := by omega
  exact ⟨_,u,by rw [u]; exact SieteHuella.gratis _ 3 J _ (base _)⟩

def longitud (J : Nat) := 14+(3*J+1)/2

theorem suficiente (J : Nat) : Cabe J (longitud J) := by
  induction J using Nat.strongRecOn with
  | ind J ih =>
    match J with
    | 0 => unfold Cabe; decide
    | 1 => unfold Cabe; decide
    | j+2 =>
      have v := ih j (by omega)
      have y : longitud (j+2)+1=(longitud j+1)+3 := by unfold longitud; omega
      unfold Cabe at v ⊢
      rw [y,Nat.pow_add 3 _ 3,Nat.pow_add 3 j 2,Nat.pow_add 4 _ 3,Nat.pow_add 2 j 2,
        Nat.mul_mul_mul_comm (3^(longitud j+1)),Nat.mul_mul_mul_comm (4^(longitud j+1)),
        Nat.mul_comm _ (3^3*3^2),Nat.mul_comm _ (4^3*2^2), Nat.mul_comm _ 72]
      rw [Nat.mul_comm _ 72] at v
      omega

def periodo (J : Nat) := 4*3^(J+4+longitud J)

theorem familia (J t : Nat) :
    (∃ l, 9*l+2=8*(88+periodo J*t) ∧ Huella J (9*l+2) (88+periodo J*t)) ∧
    ∀ l a, Lado l a → Huella J a (88+periodo J*t) → 8*(88+periodo J*t)≤9*l+2 := by
  have v : 4∣periodo J*t := ⟨_,Nat.mul_assoc _ _ _⟩
  have w : 3^(J+4+longitud J)∣periodo J*t := ⟨4*t,by unfold periodo;rw [Nat.mul_comm 4,Nat.mul_assoc]⟩
  exact ⟨exacto (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 2≤J+4+longitud J)) w) J,
    fun _ _ => minimo (suficiente J) v w⟩

#print axioms largo
#print axioms minimo
#print axioms exacto
#print axioms suficiente
#print axioms familia
end FamiliaOcho
