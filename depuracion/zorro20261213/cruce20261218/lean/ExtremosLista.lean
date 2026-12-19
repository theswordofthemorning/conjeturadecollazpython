import CotaUna
import Tramos

/-!
  Entre 2^n vecinos aparecen todos los niveles posibles una vez leídos
  los primeros n bits. El extremo alto y el bajo están a distancia n
  sea cual sea la palabra leída.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {u l : ℕ}

def vecinos (n : ℕ) := initial (2^n)

theorem todo_nivel (hl : l ≤ n) :
    ∃ r < 2^n, Tramos.binario.peso n r=l := by
  induction n generalizing l with
  | zero =>
    have : l=0 := by omega
    exact ⟨0,by decide,by rw [this]; rfl⟩
  | succ n ih =>
    obtain ⟨r,hr,he⟩ := ih (Nat.min_le_right l n)
    have h1 : r < 2^(n+1) := by rw [pow_succ]; omega
    have h2 : r+2^n < 2^(n+1) := by rw [pow_succ]; omega
    rcases Tramos.binario.par n r with ⟨h,h'⟩|⟨h,h'⟩
    · by_cases hu : l≤n
      · exact ⟨r,h1,by omega⟩
      exact ⟨_,h2,by omega⟩
    by_cases hu : l≤n
    · exact ⟨_,h2,by omega⟩
    exact ⟨r,h1,by omega⟩

theorem miembro_vecinos : p ∈ vecinos n ↔ p.1=0 ∧ p.2<2^n := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨rfl,mem_range.mp hi⟩
  rintro ⟨he,h⟩
  exact mem_image.mpr ⟨p.2,mem_range.mpr h,Prod.ext he.symm rfl⟩

theorem incluido (n : ℕ) : vecinos n ⊆ abanico n := by
  intro p hp
  obtain ⟨he,h⟩ := miembro_vecinos.mp hp
  exact miembro.mpr ⟨by omega,h⟩

theorem elige (hu : u<2^n) (hl : l ≤ n) :
    ∃ p ∈ vecinos n, (walk n u p).1=l := by
  obtain ⟨r,hr,he⟩ := todo_nivel hl
  let v := if u≤r then r-u else r+2^n-u
  have hv : v < 2^n := by unfold v;split <;> omega
  have hw : u+v=r ∨ u+v=r+2^n := by unfold v;split <;> omega
  refine ⟨(0,v),miembro_vecinos.mpr ⟨rfl,hv⟩,?_⟩
  rw [vecino,←RelojesLibres.impares]
  change Tramos.binario.peso n (u+v)=l
  rcases hw with e|e
  · rwa [e]
  rwa [e,Tramos.binario.periodo n r n le_rfl]

def Separa (A : SetP) (k n : ℕ) :=
  ∀ u < 2^k, ∃ p ∈ A, ∃ q ∈ A, gap (walk k u p) (walk k u q)=n

theorem extremos (n : ℕ) : Separa (vecinos n) n n := by
  intro u hu
  obtain ⟨p,hp,he⟩ := elige hu (Nat.zero_le _)
  obtain ⟨q,hq,hf⟩ := elige hu le_rfl
  exact ⟨p,hp,q,hq,by simp [gap,he,hf,Nat.dist]⟩

theorem Separa.sigue (h : Separa A (k+1) n) (b : ℕ) (hb : b<2) :
    Separa (push A b) k n := by
  intro u hu
  have hi : 2*u+b<2^(k+1) := by rw [pow_succ]; omega
  obtain ⟨p,hp,q,hq,he⟩ := h (2*u+b) hi
  rw [walk_low _ _ _ hb,walk_low _ _ _ hb] at he
  exact ⟨_,mem_push hp b,_,mem_push hq b,he⟩

theorem par (hp : p ∈ A) (hq : q ∈ A) (k : ℕ) : survive k p q ≤ mu 1 A k := by
  unfold survive mu media
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro i _
  by_cases hs : (A.image (walk k i)).card ≤ 1
  · have hh : walk k i p = walk k i q := card_le_one.mp hs
      _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)
    rw [indica,ite_eq_left hs,ite_eq_left hh]
  rw [indica,ite_eq_right hs]
  split <;> norm_num

theorem Separa.cota (h : Separa A k n) (j : ℕ) :
    (n:ℝ) ≤ Real.sqrt ((n:ℝ)^2+3*j)*mu 1 A (k+j) := by
  induction k generalizing A with
  | zero =>
    obtain ⟨p,hp,q,hq,he⟩ := h 0 (by decide)
    change gap p q = n at he
    rw [Nat.zero_add,←he]
    exact (Parejas.piso j p q).trans
      (mul_le_mul_of_nonneg_left (par hp hq j) (by positivity))
  | succ k ih =>
    have h1 := ih (h.sigue 0 (by decide))
    have h2 := ih (h.sigue 1 (by decide))
    rw [Nat.succ_add]
    have hv := congrArg (fun v : ℝ => Real.sqrt ((n:ℝ)^2+3*j)*v) (paso 1 A (k+j))
    linarith only [h1,h2,hv]

theorem cotas (hn : 1≤n) (j : ℕ) :
    (n:ℝ) ≤ Real.sqrt ((n:ℝ)^2+3*j)*mu 1 (vecinos n) (n+j) ∧
    Real.sqrt (n+(j:ℝ))*mu 1 (vecinos n) (n+j) ≤ L*n := by
  refine ⟨(extremos n).cota j,?_⟩
  have h := superior_una hn (n+j)
  rw [Nat.cast_add] at h
  exact (mul_le_mul_of_nonneg_left (mas_formas (incluido n) 1 (n+j))
    (Real.sqrt_nonneg _)).trans h

end
#print axioms todo_nivel
#print axioms elige
#print axioms extremos
#print axioms par
#print axioms Separa.cota
#print axioms cotas
end Listas
