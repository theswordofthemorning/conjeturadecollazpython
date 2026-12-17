/- Interacción de los retornos a −1 y −17. Índice p=t+1. -/
import CruceSiete
namespace RectanguloSiete
open Salidas Copa RelevoSiete
open TresUnos (trans)
open SaltoTrece (vuelta)

def U (p : Nat) := 9*p-2
def V (p : Nat) := 81*p-17
def Bien (p : Nat) := Junta (U p) (V p)

theorem caras {m : Nat} (h : 0<m) :
    (iterar 2 (U (8192*m))=55296*m-1 ∧ iterar 1 (U (12288*m))=55296*m-1) ∧
    (iterar 2 (U (8748*m))=59049*m-1 ∧ iterar 1 (U (13122*m))=59049*m-1) ∧
    iterar 11 (V (8192*m))=V (8748*m) ∧ iterar 11 (V (12288*m))=V (13122*m) := by
  unfold U V
  have a := vuelta17 (81*(8192*m)-17) (324*m) (by omega)
  have b := vuelta17 (81*(12288*m)-17) (486*m) (by omega)
  refine ⟨⟨?_,paso _ (by omega)⟩,⟨?_,paso _ (by omega)⟩,by omega,by omega⟩
  · rw [iterar,paso (36864*m-1) (by omega)]
    exact paso _ (by omega)
  · rw [iterar,paso (39366*m-1) (by omega)]
    exact paso _ (by omega)

theorem enlaces {m : Nat} (h : 0<m) :
    Junta (U (8192*m)) (U (12288*m)) ∧ Junta (U (8748*m)) (U (13122*m)) ∧
    Junta (V (8192*m)) (V (8748*m)) ∧ Junta (V (12288*m)) (V (13122*m)) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,u,v⟩ := caras h
  exact ⟨⟨2,1,a.trans b.symm⟩,⟨2,1,c.trans d.symm⟩,⟨11,0,u⟩,⟨11,0,v⟩⟩

theorem cerrar {m : Nat} (h : 0<m) :
    (Bien (8192*m) → Bien (12288*m) → Bien (8748*m) → Bien (13122*m)) ∧
    (Bien (12288*m) → Bien (8748*m) → Bien (13122*m) → Bien (8192*m)) ∧
    (Bien (8192*m) → Bien (8748*m) → Bien (13122*m) → Bien (12288*m)) ∧
    (Bien (8192*m) → Bien (12288*m) → Bien (13122*m) → Bien (8748*m)) := by
  obtain ⟨p,q,r,s⟩ := enlaces h
  exact ⟨fun a b c => trans (vuelta q) (trans c (trans (vuelta r)
          (trans (vuelta a) (trans p (trans b s))))),
         fun b c e => trans p (trans b (trans s
          (trans (vuelta e) (trans (vuelta q) (trans c (vuelta r)))))),
         fun a c e => trans (vuelta p) (trans a (trans r
          (trans (vuelta c) (trans q (trans e (vuelta s)))))),
         fun a b e => trans q (trans e (trans (vuelta s)
          (trans (vuelta b) (trans (vuelta p) (trans a r)))))⟩

def Franja (D p : Nat) := ¬ 2*3^(D+8) ∣ p ∧ (8192 ∣ p → 3^D ∣ p)

def Hipotesis (D : Nat) := ∀ t, CruceSiete.Conservado t → Franja D (t+1) → Par t

theorem traduccion (t : Nat) : Par t ↔ Bien (t+1) := by
  unfold Par Bien U V
  rw [show 9*(t+1)-2=9*t+7 by omega,show 81*(t+1)-17=81*t+64 by omega]

theorem base {D p : Nat} (h : Hipotesis D) (hp : 0<p) (he : 2 ∣ p) (f : Franja D p) :
    Bien p := by
  have c : CruceSiete.Conservado (p-1) := by unfold CruceSiete.Conservado; omega
  have e : p-1+1=p := by omega
  simpa only [e] using (traduccion _).mp (h _ c (by rwa [e]))

theorem alto {D : Nat} (h : Hipotesis D) (p : Nat) (hp : 0<p) (he : 2 ∣ p)
    (hd : 3^D ∣ p) : Bien p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases b : 2*3^(D+8) ∣ p
    · obtain ⟨v,rfl⟩ := b
      have eq : 2*3^(D+8)*v=13122*(3^D*v) := by
        rw [Nat.pow_add, Nat.mul_comm (3^D), ← Nat.mul_assoc, Nat.mul_assoc]
      rw [eq] at hp ⊢
      apply (cerrar (m:=3^D*v) (by omega)).1
      all_goals
        apply ih _ (by omega) (by omega) (by omega)
        rw [Nat.mul_left_comm]
        exact ⟨_,rfl⟩
    · exact base h hp he ⟨b,fun _ => hd⟩

theorem bajo {D : Nat} (h : Hipotesis D) (d p : Nat) (hp : 0<p) (he : 2 ∣ p)
    (hd : 3^D ∣ 3^d*p) : Bien p := by
  induction d generalizing p with
  | zero => rw [Nat.pow_zero,Nat.one_mul] at hd; exact alto h p hp he hd
  | succ d ih =>
    by_cases b : 8192 ∣ p
    · obtain ⟨v,rfl⟩ := b
      rw [Nat.pow_succ,Nat.mul_assoc] at hd
      have hn : 3^D ∣ 3^d*(3*v) := by
        rw [show 3^d*(3*(8192*v))=8192*(3^d*(3*v)) by
          rw [Nat.mul_left_comm 3 8192,Nat.mul_left_comm (3^d)]] at hd
        exact Nat.Coprime.dvd_of_dvd_mul_left
          ((show Nat.Coprime 3 8192 by decide).pow_left D) hd
      apply (cerrar (m:=v) (by omega)).2.1
      · apply ih _ (by omega) (by omega)
        rw [show 12288*v=4096*(3*v) by omega,Nat.mul_left_comm]
        exact Nat.dvd_mul_left_of_dvd hn _
      · apply ih _ (by omega) (by omega)
        rw [show 8748*v=2916*(3*v) by omega,Nat.mul_left_comm]
        exact Nat.dvd_mul_left_of_dvd hn _
      · apply ih _ (by omega) (by omega)
        rw [show 13122*v=4374*(3*v) by omega,Nat.mul_left_comm]
        exact Nat.dvd_mul_left_of_dvd hn _
    · by_cases g : 2*3^(D+8) ∣ p
      · have hd' := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show D≤D+8 by omega))
          (Nat.dvd_trans (Nat.dvd_mul_left _ 2) g)
        exact alto h p hp he hd'
      · exact base h hp he ⟨g,fun t => False.elim (b t)⟩

theorem equivalencia (D : Nat) : UnaClase.Todas ↔ Hipotesis D := by
  refine ⟨fun h t _ _ => fila.mp h t,?_⟩
  intro h
  apply CruceSiete.equivalencia.mpr
  intro t c
  by_cases e : 2 ∣ t+1
  · exact (traduccion _).mpr (bajo h D _ (by omega) e ⟨_,rfl⟩)
  · exact h _ c ⟨fun u => e (Nat.dvd_trans (Nat.dvd_mul_right _ _) u),by omega⟩

#print axioms caras
#print axioms cerrar
#print axioms equivalencia

def Separa (x p : Nat) := ¬(Junta x (U p) ↔ Junta x (V p))

theorem paridad {m : Nat} (h : 0<m) (x : Nat) :
    (Separa x (8192*m) ↔ Separa x (12288*m)) ↔
    (Separa x (8748*m) ↔ Separa x (13122*m)) := by
  obtain ⟨a,b,c,d⟩ := enlaces h
  have eq : ∀ {p q}, Junta p q → (Junta x p ↔ Junta x q) :=
    fun j => ⟨fun u => trans u j,fun u => trans u (vuelta j)⟩
  unfold Separa
  rw [eq a, eq b, eq c, eq d]
  by_cases i : Junta x (U (12288*m)) <;> by_cases j : Junta x (U (13122*m)) <;>
    by_cases k : Junta x (V (8748*m)) <;> by_cases l : Junta x (V (13122*m)) <;>
      simp [i,j,k,l]

theorem escala (m : Nat) :
    3*(8192*m)=2*(12288*m) ∧ 3*(8748*m)=2*(13122*m) ∧
    2187*(8192*m)=2048*(8748*m) ∧ 2187*(12288*m)=2048*(13122*m) := by omega

#print axioms paridad
#print axioms escala
end RectanguloSiete
