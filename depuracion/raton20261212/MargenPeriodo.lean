/- Estabilidad en el parámetro libre y período de la corrección al reloj. -/
import MargenEstados
namespace SeparacionP
open Salidas Copa TresUnos SieteRelojes PositivasP

theorem levantar {k a b p q v : Nat} (h : Alineado k a b p q v) (t : Nat) :
    Alineado k a b p q (v+2^k*t) := by
  obtain ⟨he,hp⟩ := h
  unfold Alineado
  dsimp only
  rw [Nat.mul_add,Nat.mul_add (3^q),←Nat.add_assoc,←Nat.add_assoc b,
    Nat.mul_left_comm (3^p) (2^k),Nat.mul_left_comm (3^q) (2^k),
    trasladar,trasladar, Transporte.peso_correr,Transporte.peso_correr,
    he,←Nat.mul_assoc (3^_) (3^p),←Nat.mul_assoc (3^_) (3^q),
    ←Nat.pow_add,←Nat.pow_add,hp]
  exact ⟨rfl,rfl⟩

theorem multiplo {k C : Nat} (v : Nat) (hc : C%2=1) :
    ∃ t s, 0<t ∧ C*t=v+2^k*s := by
  obtain ⟨w,_,hw⟩ := Dirigir.hay_resto k 0 C _ hc (Nat.mod_lt v (Nat.two_pow_pos k))
  rw [Nat.zero_add] at hw
  obtain ⟨u,z,hz⟩ := Nat.mod_eq_mod_iff.mp hw
  refine ⟨w+2^k*(u+1), z+(C*(u+1)-u), ?_, ?_⟩
  · exact Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos u))
  rw [Nat.mul_comm u,Nat.mul_comm z] at hz
  have ht : u≤C*(u+1) := Nat.le_trans (by omega : u≤u+1) (Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.mul_add,Nat.mul_left_comm C (2^k),Nat.mul_add (2^k) z,
    ←Nat.add_assoc,←hz,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le ht]

def Opcion (x m k : Nat) := ∃ v, Local x m k v

theorem eleccion {x m k C : Nat} (hc : C%2=1) :
    Opcion x m k ↔ ∃ t, 0<t ∧ Local x m k (C*t) := by
  refine ⟨?_,fun ⟨t,_,h⟩ => ⟨C*t,h⟩⟩
  rintro ⟨v,d,hd,hu,h⟩
  obtain ⟨t,s,ht,he⟩ := multiplo (k:=k) v hc
  exact ⟨t,ht,d,hd,hu,by rw [he]; exact levantar h s⟩

theorem opcion_encuentro {x m k C : Nat} (hc : C%2=1) (ho : Opcion x m k) :
    ∃ t, 0<t ∧ Encuentro (x+2^m*(C*t)) (m+k) := by
  obtain ⟨t,ht,hl⟩ := (eleccion hc).mp ho
  exact ⟨t,ht,local_encuentro hl⟩

theorem exacto {x m k C D : Nat} (hx : 0<x) (hc : C%2=1)
    (hs : Separados (m+k+14) D) (hl : D*(2^(m+k)*destino x 7)<3^m*C) :
    (∃ t, 0<t ∧ Encuentro (x+2^m*(C*t)) (m+k)) ↔ Opcion x m k := by
  refine ⟨?_,opcion_encuentro hc⟩
  rintro ⟨t,ht,h⟩
  exact ⟨C*t,(criterio hx hs (Nat.lt_of_lt_of_le hl
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ht)))).mp h⟩

#print axioms exacto


def EnCiclo (x m : Nat) := ∀ d, d≤7 →
  (iterar m (destino x d)=1 ∨ iterar m (destino x d)=2)

theorem dos {x m : Nat} (he : iterar m x=1 ∨ iterar m x=2) :
    iterar (m+2) x=iterar m x ∧ peso (m+2) x=peso m x+1 := by
  rw [sumar,InicioTernario.peso_suma]
  rcases he with h|h
  · rw [h,show iterar 2 1=1 by decide,show peso 2 1=1 by decide]
    exact ⟨rfl,rfl⟩
  · rw [h,show iterar 2 2=2 by decide,show peso 2 2=1 by decide]
    exact ⟨rfl,rfl⟩

theorem periodo_local {x m : Nat} (he : EnCiclo x m) (k v : Nat) :
    Local x (m+2) k v ↔ Local x m k (3*v) := by
  have ho := he 0 (by decide)
  rw [Dirigir.destino_cero] at ho
  have hf : ∀ d, d≤7 →
      (Alineado k (iterar (m+2) x) (iterar (m+2) (destino x d))
        (peso (m+2) x) (peso (m+2) (destino x d)+2*d) v ↔
      Alineado k (iterar m x) (iterar m (destino x d))
        (peso m x) (peso m (destino x d)+2*d) (3*v)) := by
    intro d hd
    obtain ⟨ha,hp⟩ := dos ho
    obtain ⟨hb,hq⟩ := dos (he d hd)
    rw [ha,hb,hp,hq,show peso m (destino x d)+1+2*d=peso m (destino x d)+2*d+1 by omega]
    simp only [Alineado,Nat.pow_succ,Nat.mul_assoc,←Nat.add_assoc,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨d,hd,hu,h⟩
    exact ⟨d,hd,hu,(hf d hu).mp h⟩
  rintro ⟨d,hd,hu,h⟩
  exact ⟨d,hd,hu,(hf d hu).mpr h⟩

theorem periodo {x m : Nat} (he : EnCiclo x m) (k : Nat) :
    Opcion x (m+2) k ↔ Opcion x m k := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨3*v,(periodo_local he k v).mp h⟩
  intro h
  obtain ⟨t,_,ht⟩ := (eleccion (C:=3) (by decide)).mp h
  exact ⟨t,(periodo_local he k t).mpr ht⟩

#print axioms periodo


theorem ciclos {x n M : Nat} (ht : Testigo x n M) : EnCiclo x n := by
  intro d hd
  by_cases hz : d=0
  · rw [hz,Dirigir.destino_cero]
    exact Or.inr ht.1.1
  exact Or.inl (datos ht (by omega) hd).1

theorem siguiente {x m : Nat} (he : EnCiclo x m) : EnCiclo x (m+1) := by
  intro d hd
  rw [sumar]
  rcases he d hd with h|h <;> rw [h] <;> decide

theorem repetir {x m : Nat} (he : EnCiclo x m) (k r : Nat) :
    Opcion x (m+2*r) k ↔ Opcion x m k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : EnCiclo x (m+2*r) := by
      generalize 2*r=t
      induction t with
      | zero => exact he
      | succ _ h => exact siguiente h
    rw [Nat.mul_succ,←Nat.add_assoc,periodo hs]
    exact ih

#print axioms repetir
end SeparacionP
