import CrucesFases

/-!
  Un cruce determina una sola palabra de i+1+d bits. Al condicionarlo
  en los primeros i+1, el comienzo de la derecha tiene d bits libres.
-/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

theorem solo_local (d a : ℕ) : Local d (marca (fun x => Sigue d x a)) := by
  intro n r
  have he : 2^d∣2^d*n := dvd_mul_right ..
  refine if_congr ?_ rfl rfl
  dsimp only
  rw [sigue,sigue,add_assoc,Nat.dvd_add_right he]

theorem solo_media (d a : ℕ) : mediaB d (marca (fun x => Sigue d x a)) = 1/2^d := by
  have hu : {x∈range (2^d) | Sigue d x a} = {espejo d a} := by
    apply Finset.ext
    intro x
    rw [mem_filter,mem_range,mem_singleton]
    have he := (sigue d _ a).mpr (entero d a)
    have hl : espejo d a<2^d := Nat.mod_lt _ (by positivity)
    constructor
    · rintro ⟨hx,h⟩
      have hf : x+a ≡ espejo d a+a [MOD 2^d] :=
        (Nat.dvd_iff_mod_eq_zero.mp ((sigue ..).mp h)).trans
          (Nat.dvd_iff_mod_eq_zero.mp (entero ..)).symm
      exact (hf.add_right_cancel' a).eq_of_lt_of_lt hx hl
    rintro rfl
    exact ⟨hl,he⟩
  rw [proporcion,hu,card_singleton,Nat.cast_one]

def dos (j d : ℕ) (p : ℕ × ℕ) (x : ℕ) :=
  Sigue j x p.1 ∧ Sigue d (iterar j x) (F p.2)

theorem dos_media (j d : ℕ) (p : ℕ × ℕ) :
    mediaB (j+d) (marca (dos j d p)) = 1/2^(j+d) := by
  have he : marca (dos j d p) =
      fun x => marca (fun x => Sigue j x p.1) x *
        marca (fun x => Sigue d x (F p.2)) (iterar j x) := by
    funext x
    by_cases h : Sigue j x p.1 <;> by_cases g : Sigue d (iterar j x) (F p.2) <;>
      simp [marca,dos,h,g]
  rw [he,factor (solo_local j p.1) (solo_local d (F p.2)),solo_media,solo_media,pow_add]
  ring

theorem dos_seis {p : ℕ × ℕ} (hp : p∈cruces i v)
    (hd : 10≤d) (hv : i+1+v=d) (hx : dos (i+1) d p x) : Sigue 6 x p.1 :=
  acorta ((solapa hx.1 hx.2 (by omega : v≤d)).mpr (par.mp hp).2.2.1) (by omega)

theorem dos_sola {p q : ℕ × ℕ} (hp : p∈cruces i v) (hq : q∈cruces i v)
    (hd : 10≤d) (hv : i+1+v=d)
    (hx : dos (i+1) d p x) (hy : dos (i+1) d q x) : p=q := by
  apply Prod.ext
  · exact sola (par.mp hp).1 (par.mp hq).1 (dos_seis hp hd hv hx) (dos_seis hq hd hv hy)
  have ha := (par.mp hp).2.1
  have hb := (par.mp hq).2.1
  exact inyectiva _ ha _ hb (sola (vueltas.2 _ ha) (vueltas.2 _ hb)
    (acorta hx.2 (by omega)) (acorta hy.2 (by omega)))

theorem suma_marca {α : Type} {S : Finset α} {P : α → ℕ → Prop} {Q : ℕ → Prop}
    (he : Q x ↔ ∃ p∈S, P p x)
    (hu : ∀ p∈S, ∀ q∈S, P p x → P q x → p=q) :
    marca Q x = ∑ p∈S, marca (P p) x := by
  by_cases h : Q x
  · obtain ⟨p,hp,hx⟩ := he.mp h
    rw [sum_eq_single_of_mem p hp]
    · simp [marca,h,hx]
    intro q hq hne
    have hn : ¬ P q x := fun t => hne (hu q hq p hp t hx)
    simp [marca,hn]
  rw [show marca Q x=0 by simp [marca,h]]
  symm
  exact sum_eq_zero (fun p hp => by
    have ht : ¬P p x := fun t => h (he.mpr ⟨p,hp,t⟩)
    simp [marca,ht])

theorem suma_media {α : Type} (k : ℕ) (S : Finset α) (f : α → ℕ → ℝ) :
    mediaB k (fun x => ∑ p∈S, f p x) = ∑ p∈S, mediaB k (f p) := by
  unfold mediaB
  rw [sum_comm,sum_div]

theorem cuenta (hd : 10≤d) (hi : 1 ≤ i) (hv : i+1+v=d) (hj : i+1<d) :
    mediaB (i+1+d) (marca (proxima d (i+1))) = (#(cruces 0 v):ℝ)/2^(i+1+d) := by
  have he : marca (proxima d (i+1)) = fun x => ∑ p∈cruces i v, marca (dos (i+1) d p) x := by
    funext x
    apply suma_marca _ (fun _ hp _ hq => dos_sola hp hq hd hv)
    rw [encontro hd hi hv hj]
    constructor
    · rintro ⟨a,ha,b,hb,h,hs,ht⟩
      exact ⟨(a,b),par.mpr ⟨ha,hb,h⟩,hs,ht⟩
    rintro ⟨p,hp,hs,ht⟩
    obtain ⟨ha,hb,h⟩ := par.mp hp
    exact ⟨p.1,ha,p.2,hb,h,hs,ht⟩
  rw [he,suma_media _ _ (fun p => marca (dos (i+1) d p))]
  simp only [dos_media,sum_const,nsmul_eq_mul,numera i v]
  ring

#print axioms solo_local
#print axioms solo_media
#print axioms dos_media
#print axioms dos_seis
#print axioms dos_sola
#print axioms suma_marca
#print axioms suma_media
#print axioms cuenta
end
end Baile.Solape
