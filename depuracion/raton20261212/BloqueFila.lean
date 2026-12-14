/- La misma cuenta sólo necesita índices de una fila de 729. -/
import UmbralExtensiones
namespace Extensiones
open Salidas TresUnos Copa PodaM FrecuenciaRama PlazoRama

def fila (k h j : Nat) := k+2^h*(2^(h+h+h)+j)
def medio (p k : Nat) := base p k/2
def exitos729 (p k h : Nat) :=
  (List.range (2^h)).countP (fun j =>
    mira (escalaQ (fila k h j)) (medio p (fila k h j)))

theorem escala_fila {k h j : Nat} (hk : k<2^h) (hj : j<2^h) :
    escalaQ (fila k h j)=h+h := by
  have hh := Nat.mul_le_mul_left (2^h) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ,←Nat.pow_add] at hh
  have hp := Nat.two_pow_pos (h+h+h+h)
  have hu := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h+h≤h+h+h+h)
  unfold escalaQ fila
  rw [Nat.mul_add,←Nat.pow_add,show h+(h+h+h)=h+h+h+h by omega]
  apply Nat.le_antisymm
  · have ht : (k+(2^(h+h+h+h)+2^h*j)+1).log2 < h+h+h+h+2 :=
      (Nat.log2_lt (by omega)).mpr (by rw [Nat.pow_add _ _ 2]; omega)
    omega
  have ht : h+h+h+h ≤ (k+(2^(h+h+h+h)+2^h*j)+1).log2 :=
    (Nat.le_log2 (by omega)).mpr (by omega)
  omega

theorem medio_fila (p k h j : Nat) :
    medio p (fila k h j)=medio p k+2^h*(3^(p+1)*(2^(h+h+h)+j)) := by
  have h1 := mitad_base p (fila k h j)
  have h2 := mitad_base p k
  have ha (z : Nat) : base p (k+z) = base p k+2*(3^(p+1)*z) := by
    unfold base
    rw [show 6*(k+z)+1=6*k+1+6*z by omega,Nat.mul_add,← Nat.mul_assoc _ 6,
        Nat.pow_succ,Nat.mul_assoc (3^p) 6,Nat.mul_assoc (3^p) 3,Nat.mul_left_comm _ 3,
        Nat.mul_left_comm _ 6]
    omega
  change base p (fila k h j)/2=base p k/2+_
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [h1,Nat.mul_add,h2,fila,ha,Nat.mul_left_comm (3^(p+1))]

theorem total_fila {k h : Nat} (hk : k<2^h) (p : Nat) :
    exitos729 p k h=tras h h 0 6 (medio p k) (729*medio p k) := by
  have ho : 3^(p+1)%2=1 := by rw [Nat.pow_mod]; simp
  unfold exitos729 tras cuenta
  conv => rhs; rw [← (afin_impar 0 h _ ho).countP_eq,List.countP_map]
  apply List.countP_congr
  intro j hj
  simp only [Function.comp_apply,escala_fila hk (List.mem_range.mp hj),medio_fila]
  have he : (0+3^(p+1)*j)%2^h%2^h=(3^(p+1)*(2^(h+h+h)+j))%2^h := by
    rw [Nat.zero_add,Nat.mod_mod,Nat.mul_add,show h+h+h=h+(h+h) by omega,Nat.pow_add 2 h (h+h),
        Nat.mul_left_comm (3^(p+1)) (2^h),Nat.mul_add_mod]
  rw [mismos_bits _ _ _ _ he,←prefijo,Nat.pow_zero,Nat.one_mul,show 3^6=729 by decide]
  simp only [mira,Apto,Bool.and_eq_true,beq_iff_eq,Nat.zero_add,Nat.mul_add 729,
    Nat.mul_left_comm 729 (2^h)]

theorem tras_uno (p k : Nat) :
    iterar 1 (base p k)=medio p k ∧ iterar 1 (729*base p k)=729*medio p k := by
  have he : base p k=2*medio p k := (mitad_base p k).symm
  rw [he,Nat.mul_left_comm 729]
  simp [iterar,T]

theorem criterio_fila {p : Nat} (hp : 1≤p) : CotaRama.Ley ↔
    ∀ k, Resta729 p k → ∀ a, ∃ r, a≤r ∧ 2^(127*r)<exitos729 p k (128*r) := by
  constructor
  · intro hc k _ a
    have hx := hc (base p k) (by unfold base; omega)
    have hy := hc (729*base p k) (by unfold base; omega)
    obtain ⟨h1,h2⟩ := tras_uno p k
    have ha : Llega (medio p k) := by rw [←h1,avanza]; exact hx
    have hb : Llega (729*medio p k) := by rw [←h2,avanza]; exact hy
    obtain ⟨r,hr,he⟩ := abundancia ha hb 0 6 (k+a)
    refine ⟨r,by omega,?_⟩
    rwa [total_fila (by have := Nat.lt_two_pow_self (n:=128*r); omega : k<2^(128*r))]
  intro h
  apply (frecuencia hp).mpr
  intro k hk
  apply volver (b:=1) (p:=0) (q:=6)
  rw [(tras_uno p k).1,(tras_uno p k).2]
  intro a
  obtain ⟨r,hr,he⟩ := h k hk (k+a)
  refine ⟨r,by omega,?_⟩
  rwa [total_fila (by have := Nat.lt_two_pow_self (n:=128*r); omega : k<2^(128*r))] at he

#print axioms escala_fila
#print axioms total_fila
#print axioms criterio_fila
end Extensiones
