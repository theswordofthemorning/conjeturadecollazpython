/- Barrera con relojes independientes para los otros 14 puntos. -/
import FuegoNucleo

namespace NucleoPositivo
open Salidas Fuego

def otros := [5,7,10,17,25,37,55,82,41,61,91,136,68,34]
def ciclos := 1 :: otros
def sombra (i h : Nat) := (huella i h).1

theorem siguiente (i h : Nat) : sombra (i+1) h=U (sombra i h) := by
  induction i generalizing h with
  | zero => rfl
  | succ i ih => exact ih (U h)

theorem tabla : ∀ h ∈ otros,
    sombra 88 h ∈ ciclos ∧ sombra 88 (729*h) ∈ ciclos ∧
    sombra 88 h ≠ sombra 88 (729*h) := by decide +kernel

theorem permuta : ∀ u ∈ ciclos, u<256 ∧ U u ∈ ciclos ∧
    ∀ v ∈ ciclos, U u=U v → u=v := by decide +kernel

theorem quedan {h : Nat} (hh : h ∈ otros) (i : Nat) :
    sombra (i+88) h ∈ ciclos ∧ sombra (i+88) (729*h) ∈ ciclos ∧
    sombra (i+88) h ≠ sombra (i+88) (729*h) := by
  induction i with
  | zero => exact tabla h hh
  | succ i ih =>
    rw [Nat.succ_add,siguiente (i+88) h,siguiente (i+88) (729*h)]
    obtain ⟨hl,hr,hd⟩ := ih
    exact ⟨(permuta _ hl).2.1,(permuta _ hr).2.1,fun e => hd ((permuta _ hl).2.2 _ hr e)⟩

theorem expandir {a i h x u : Nat} (hx : x+h=2^a*u) (hi : i≤a) :
    iterar i x+sombra i h=(3^(huella i h).2*2^(a-i))*u := by
  rw [Nat.mul_assoc]
  apply imitar
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hi,hx]

theorem por256 (p q : Nat) (hq : 8≤q) (u : Nat) :
    ∃ t, 3^p*2^q*u=256*t := by
  refine ⟨3^p*2^(q-8)*u,?_⟩
  rw [← Nat.mul_assoc 256,Nat.mul_left_comm 256,show 256=2^8 by decide,← Nat.pow_add,
      Nat.add_sub_of_le hq]

theorem resto_igual {p q r s u v w z : Nat} (hq : 8≤q) (hs : 8≤s)
    (hv : v<256) (hw : w<256) (he : z+v=3^p*2^q*u) (hf : z+w=3^r*2^s*u) :
    v=w := by
  obtain ⟨a,ha⟩ := por256 p q hq u
  obtain ⟨b,hb⟩ := por256 r s hs u
  omega

theorem sin_cita_ciclos {a h x u i j : Nat} (hh : h ∈ ciclos) (hx : x+h=2^a*u)
    (hu : 0<u) (hi : i+96≤a) (hj : j+96≤a) :
    iterar i x≠iterar j (729*x) := by
  rcases List.mem_cons.mp hh with rfl|hh
  · exact sin_cita hx hu (by omega) (by omega)
  intro he
  have hl := congrArg (iterar 88) he
  rw [← sumar,← sumar] at hl
  have hy : 729*x+729*h=2^a*(729*u) := by
    rw [← Nat.mul_add,hx,Nat.mul_left_comm]
  have h1 := expandir hx (by omega : i+88≤a)
  have h2 := expandir hy (by omega : j+88≤a)
  rw [← hl] at h2
  have h3 : 3^(huella (j+88) (729*h)).2*2^(a-(j+88))*(729*u)=
      3^((huella (j+88) (729*h)).2+6)*2^(a-(j+88))*u := by
    rw [Nat.pow_add,show 3^6=729 by decide,Nat.mul_right_comm _ 729, ← Nat.mul_assoc]
  rw [h3] at h2
  have hl1 := (permuta _ (quedan hh i).1).1
  have hl2 := (permuta _ (quedan hh j).2.1).1
  have eq := resto_igual (by omega) (by omega) hl1 hl2 h1 h2
  rw [← eq, h1] at h2
  have hm := separar_potencias (Nat.eq_of_mul_eq_mul_right hu h2)
  have hij : i=j := by omega
  rw [hij] at eq
  exact (quedan hh j).2.2 eq

#print axioms sin_cita_ciclos
end NucleoPositivo
