import CodexBHuecosBinomiales
import CodexBMaximo

/- Codex B · Un solo acierto con parámetro suficientemente grande
   ya fuerza la igualdad de pendientes de esas dos ramas.
   Tras compensar la diferencia de bits se conservan ambas fechas. -/
namespace CodexBPendientePorCita
open Salidas Reinicios CodexBPendientesImpares
attribute [local irreducible] T iterar peso
variable {x y a b i j D d e n u v A B : ℕ}

def umbral (x y D : ℕ) := 6^D*(max x y+1)
def pendiente (i j x a n : ℕ) := 2^j*3^peso i (x+a*n)*a

theorem cota (l : i≤D) (r : j≤D) (g : 6^D*(x+1)≤n) (a : ℕ) :
    pendiente i j x a n*n ≤ 2^j*(2^i*iterar i (x+a*n)) ∧
    2^j*(2^i*iterar i (x+a*n)) < pendiente i j x a n*n+n := by
  let w := peso i (x+a*n)
  have p : 0<2^j := by positivity
  have h := Nat.mul_le_mul_left (2^j) (BasesPadres.cota i (x+a*n))
  have t := CodexBMaximo.techo i (x+a*n)
  rw [PrecioCamino.bruto,mul_add,mul_one,mul_add (3^_)] at t
  have s : 2^j*(3^w*x+3^i)≤n := by
    have f : w ≤ i := CodexBTrazo.cota _ _
    calc
      _ ≤ 2^j*(3^i*x+3^i) := Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) f)) _)
      _ = 2^j*3^i*(x+1) := by ring
      _ ≤ 2^D*3^D*(x+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) r) (Nat.pow_le_pow_right (by decide) l))
      _ ≤ _ := by rw [←mul_pow];exact g
  have b : 2^i*iterar i (x+a*n)<3^w*(a*n)+(3^w*x+3^i) := by
    have : 0<2^i := by positivity
    unfold w;omega
  unfold pendiente
  simp only [mul_assoc]
  constructor
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))).trans h
  have q := Nat.mul_lt_mul_of_pos_left b p
  rw [mul_add (2^j)] at q
  exact q.trans_le (Nat.add_le_add_left s _)

theorem entera (l : i≤D) (r : j≤D) (g : umbral x y D≤n)
    (f : iterar i (x+a*n)=iterar j (y+b*n)) :
    pendiente i j x a n=pendiente j i y b n := by
  unfold umbral at g
  have h := cota l r ((Nat.mul_le_mul_left (6^D)
    (Nat.add_le_add_right (le_max_left x y) 1)).trans g) a
  have t := cota r l ((Nat.mul_le_mul_left (6^D)
    (Nat.add_le_add_right (le_max_right x y) 1)).trans g) b
  rw [f,mul_left_comm (2^j) (2^i)] at h
  rcases lt_trichotomy (pendiente i j x a n) (pendiente j i y b n) with z|z|z
  · have q := Nat.mul_le_mul_right n z
    rw [Nat.succ_mul] at q;omega
  · exact z
  have q := Nat.mul_le_mul_right n z
  rw [Nat.succ_mul] at q;omega

theorem descompone (p : Odd a) (q : Odd b) (l : i≤D) (r : j≤D)
    (g : umbral x y D≤n) (f : iterar i (x+2^d*a*n)=iterar j (y+2^e*b*n)) :
    j+d=i+e ∧ forma i (x+2^d*a*n) a=forma j (y+2^e*b*n) b := by
  have h := entera l r g f
  unfold pendiente at h
  rw [mul_mul_mul_comm,mul_mul_mul_comm (2^i),←pow_add,←pow_add] at h
  have v : Odd (3:ℕ) := by decide
  obtain ⟨k,s⟩ := dos (v.pow.mul p) (v.pow.mul q) h
  exact ⟨k,Prod.ext f s⟩

theorem alarga (g : forma i x a=forma j y b) (r : ℕ) :
    forma (i+r) x a=forma (j+r) y b := by
  rw [forma,forma,Prod.mk.injEq] at g
  rw [forma,forma,Prod.mk.injEq,sumar,sumar,Cota.sumaPeso,Cota.sumaPeso,g.1,
    pow_add,pow_add,mul_right_comm _ _ a,mul_right_comm _ _ b,g.2]
  exact ⟨rfl,rfl⟩

theorem traslada (p : Odd a) (q : Odd b) (g : umbral x y D≤n)
    (f : Cita D (x+2^d*a*n) (y+2^e*b*n)) :
    forma (d+(D-max d e)) (x+2^d*a*n) a=forma (e+(D-max d e)) (y+2^e*b*n) b := by
  obtain ⟨i,l,j,r,h⟩ := f
  obtain ⟨k,v⟩ := descompone p q l r g h
  obtain ⟨u,z⟩ := Nat.exists_eq_add_of_le (by omega : i≤d+(D-max d e))
  rw [z,show e+(D-max d e)=j+u by omega]
  exact alarga v _

end CodexBPendientePorCita
#print axioms CodexBPendientePorCita.cota
#print axioms CodexBPendientePorCita.entera
#print axioms CodexBPendientePorCita.descompone
#print axioms CodexBPendientePorCita.traslada

