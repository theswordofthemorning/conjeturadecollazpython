import CoberturaLarga

/-!
  Unión literal de las posiciones de todas las copias de longitud ≥d
  dentro de k canciones. En el interior sólo hay que mirar 2*d−1 paridades.
  Los d−1 extremos de cada lado se incluyen sin asumir que estén cubiertos.
-/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

def paso (d k x j : ℕ) :=
  ∃ i, i ≤ j ∧ j < i+d ∧ i+d≤k ∧ copia d (iterar i x)

def unionReal (d k x : ℕ) := {j∈range k | paso d k x j}

theorem mayor (hd : 0<d) : paso d k x j ↔
    ∃ i n, i ≤ j ∧ j < i+n ∧ i+n≤k ∧ d≤n ∧ copia n (iterar i x) := by
  constructor
  · rintro ⟨i,hi,hj,hk,hc⟩
    exact ⟨i,d,hi,hj,hk,le_rfl,hc⟩
  rintro ⟨i,n,hi,hj,hk,hn,hc⟩
  let u := min (i+n-d) j
  have ht : i ≤ u := by unfold u;omega
  have hu : u-i+d≤n := by unfold u;omega
  refine ⟨u,min_le_right ..,by unfold u;omega,by unfold u;omega,?_⟩
  have ho := interna hu hc
  rwa [←tirada,Nat.add_sub_of_le ht] at ho

theorem interior (hd : 0<d) (hi : i+(2*d-1)≤k) :
    paso d k x (i+(d-1)) ↔ cubierta d (iterar i x) := by
  constructor
  · rintro ⟨j,hj,he,_,hc⟩
    refine ⟨j-i,by omega,?_⟩
    rwa [←tirada,Nat.add_sub_of_le (by omega : i≤j)]
  rintro ⟨j,hj,hc⟩
  exact ⟨i+j,by omega,by omega,by omega,by rwa [tirada]⟩

def puestos (d k x : ℕ) := puntos (cubierta d) (k-(2*d-1-1)) x
def centros (d k x : ℕ) := (puestos d k x).image (fun i => i+(d-1))

theorem internos (hd : 0<d) : centros d k x ⊆ unionReal d k x := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨ht,hc⟩ := mem_filter.mp hi
  have hl := mem_range.mp ht
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), (interior hd (by omega)).mpr hc⟩

theorem externos (hd : 0<d) : unionReal d k x ⊆
    centros d k x ∪ range (d-1) ∪ Ico (k-(d-1)) k := by
  intro j hj
  obtain ⟨ht,hc⟩ := mem_filter.mp hj
  have hl := mem_range.mp ht
  simp only [mem_union,mem_Ico,mem_range]
  by_cases h : j<d-1
  · exact .inl (.inr h)
  by_cases h' : k-(d-1) ≤ j
  · exact .inr ⟨h',hl⟩
  left;left
  have he : j-(d-1)+(d-1)=j := by omega
  refine mem_image.mpr ⟨j-(d-1),mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,he⟩
  apply (interior (k:=k) hd (by omega)).mp
  rwa [he]

theorem bordes (hd : 0<d) (k x : ℕ) :
    #(puestos d k x) ≤ #(unionReal d k x) ∧
    #(unionReal d k x) ≤ #(puestos d k x)+2*(d-1) := by
  have he : #(centros d k x)=#(puestos d k x) :=
    card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  have ha := card_le_card (internos (x:=x) (k:=k) hd)
  have hb := (card_le_card (externos (x:=x) (k:=k) hd)).trans (card_union_le ..)
  have hc := card_union_le (centros d k x) (range (d-1))
  rw [Nat.card_Ico] at hb
  rw [card_range] at hc
  omega

def proporcionada (d : ℕ) (ε : ℝ) (k x : ℕ) :=
  |(#(unionReal d k x):ℝ) - k*tasa (cubierta d) (2*d-1)| <
    (k:ℝ)*ε+2*((d-1:ℕ):ℝ)

theorem proporcion_real (hd : 0<d) (he : 0<ε)
    (h : equilibrada (cubierta d) (2*d-1) ε k x) :
    proporcionada d ε k x := by
  let t := tasa (cubierta d) (2*d-1)
  let l := k-(2*d-1-1)
  obtain ⟨ha,hb⟩ := bordes hd k x
  have hc : (#(puestos d k x):ℝ)≤#(unionReal d k x) := by exact_mod_cast ha
  have hr : (#(unionReal d k x):ℝ)≤#(puestos d k x)+2*((d-1:ℕ):ℝ) := by exact_mod_cast hb
  have hs : |(#(puestos d k x):ℝ)-l*t| < l*ε := conjunta (by omega) h
  have hl : (l:ℝ) ≤ k := by exact_mod_cast Nat.sub_le ..
  have hp : (k:ℝ) ≤ l+2*((d-1:ℕ):ℝ) := by exact_mod_cast (show k≤l+2*(d-1) by unfold l;omega)
  obtain ⟨hp0,hp1⟩ : 0≤t ∧ t≤1 := cotas_tasa ..
  have hu := mul_le_mul_of_nonneg_right hl he.le
  have hv := mul_le_mul_of_nonneg_right hl hp0
  have hw := mul_le_of_le_one_right (sub_nonneg.mpr hl) hp1
  obtain ⟨h1,h2⟩ := abs_lt.mp hs
  change |(#(unionReal d k x):ℝ) - k*t| < (k:ℝ)*ε+2*((d-1:ℕ):ℝ)
  rw [abs_lt]
  constructor <;> linarith only [hc,hr,h1,h2,hu,hv,hw,hp]

theorem tipica (hd : 0<d) (he : 0<ε) (hu : ε≤2) (hw : Odd w) (c : ℕ) (hm : 0<m) :
    Summable (costeQ (fun x => ¬proporcionada d ε (plazo m x) (c+w*x))) := by
  refine suma_subconjunto ?_ (desequilibrio (periodo hd) (by omega) he hu hw c hm)
  exact fun x h hg => h (proporcion_real hd he hg)

#print axioms mayor
#print axioms interior
#print axioms internos
#print axioms externos
#print axioms bordes
#print axioms proporcion_real
#print axioms tipica
end
end Baile.Solape
