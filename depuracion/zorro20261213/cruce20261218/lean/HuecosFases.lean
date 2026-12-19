import DosCopias

/-!
  Distancia al comienzo siguiente dentro de una copia. Si quedan huecos
  entre los dos comienzos, se comparan las fases al entrar y al salir
  del solape. La forma vale desde longitud 10.
-/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

def proxima (d j x : ℕ) :=
  copia d x ∧ copia d (iterar j x) ∧ ∀ i, 0 < i → i < j → ¬copia d (iterar i x)

theorem junta (hd : 7≤d) : proxima d 1 x ↔ copia (d+1) x := by
  constructor
  · rintro ⟨hx,hy,_⟩
    obtain ⟨a,ha,hx⟩ := tiene.mp hx
    rw [add_comm d]
    exact tiene.mpr ⟨a,ha,une hd ha hx hy⟩
  intro h
  have ho := interna (i:=0) (j:=d) (by omega : 0+d≤d+1) h
  exact ⟨ho, interna (by omega) h, fun i hi hj => by omega⟩

theorem alejada (hj : 2≤j) (h : proxima d j x) : d<j+6 := by
  by_contra! hi
  exact h.2.2 1 (by decide) hj (intermedia hi (by omega) h.1 h.2.1)

theorem hueco (hd : 10≤d) (hj : j<d) (hx : copia d x) (hy : copia d (iterar j x))
    (ho : ¬copia d (iterar 1 x)) (hu : ¬copia d (iterar (j-1) x)) : proxima d j x := by
  refine ⟨hx,hy,?_⟩
  intro i hi ht ha
  by_cases h : i+6≤d
  · exact ho (intermedia h hi hx ha)
  have hm : j-i+6≤d := by omega
  rw [show j=i+(j-i) by omega,tirada] at hy
  apply hu
  rw [show j-1=i+(j-i-1) by omega,tirada]
  exact intermedia hm (by omega) ha hy

def ajuste (v a b : ℕ) :=
  F b%2^v=F a%2^v

def cruce (v a b : ℕ) :=
  ajuste v a b ∧ ¬ ajuste (v+1) a b ∧ a%2≠b%2

theorem solapa (hx : Sigue (i+1) x a) (hy : Sigue d (iterar (i+1) x) (F b))
    (hv : v≤d) :
    Sigue (i+1+v) x a ↔ ajuste v (referencia i a) b := by
  rw [parte, and_iff_right hx,adelante]
  exact igual (acorta hy hv)

theorem penultima (hd : 7≤d) (hb : b∈fases) (hx : Sigue (i+1) x a)
    (hy : Sigue d (iterar (i+1) x) (F b)) :
    copia d (iterar i x) ↔ referencia i a%2=b%2 := by
  rw [tirada] at hy
  have he : (iterar i x)%2=referencia i a%2 := (show Sigue 1 (iterar i x) (referencia i a)
    from ((parte i 1 x a).mp hx).2).1
  constructor
  · intro h
    obtain ⟨z,hz,hz'⟩ := tiene.mp h
    have hp : Sigue (1+d) (iterar i x) z := une hd hz hz' (tiene.mpr ⟨F b,vueltas.2 b hb,hy⟩)
    have hs := (parte 1 d _ _).mp hp
    have ha : F z = F b := sola (vueltas.2 z hz) (vueltas.2 b hb)
      (acorta hs.2 (by omega)) (acorta hy (by omega))
    rw [←inyectiva z hz b hb ha]
    exact he.symm.trans hs.1.1
  intro h
  have ha : Sigue (1+d) (iterar i x) b :=
    (parte ..).mpr ⟨⟨he.trans h,trivial⟩,hy⟩
  exact tiene.mpr ⟨b,hb,acorta ha (by omega)⟩

theorem encontro (hd : 10≤d) (hi : 1 ≤ i) (hv : i+1+v=d) (hj : i+1<d) :
    proxima d (i+1) x ↔
      ∃ a∈fases, ∃ b∈fases, cruce v (referencia i a) b ∧
        Sigue (i+1) x a ∧ Sigue d (iterar (i+1) x) (F b) := by
  constructor
  · intro h
    obtain ⟨a,ha,hs⟩ := tiene.mp h.1
    obtain ⟨c,hc,hy⟩ := tiene.mp h.2.1
    obtain ⟨b,hb,rfl⟩ := anterior c hc
    have hx := acorta hs hj.le
    refine ⟨a,ha,b,hb,⟨(solapa hx hy (by omega : v≤d)).mp (hv.symm ▸ hs),?_,?_⟩,hx,hy⟩
    · intro hu
      have he := (solapa hx hy (by omega : v+1≤d)).mpr hu
      exact h.2.2 1 (by omega) (by omega) (tiene.mpr ⟨_,cerrada ha 1,residual he (by omega)⟩)
    exact fun e => h.2.2 i hi (by omega) ((penultima (by omega) hb hx hy).mpr e)
  rintro ⟨a,ha,b,hb,⟨h1,h2,h3⟩,hx,hy⟩
  have hs : Sigue d x a := by rw [←hv]; exact (solapa hx hy (by omega)).mpr h1
  refine hueco hd hj (tiene.mpr ⟨a,ha,hs⟩) (tiene.mpr ⟨_,vueltas.2 b hb,hy⟩) ?_ ?_
  · intro ho
    have he := une (by omega) ha hs ho
    exact h2 ((solapa hx hy (by omega : v+1≤d)).mp (by rwa [show i+1+(v+1)=1+d by omega]))
  rw [Nat.add_sub_cancel]
  exact fun ho => h3 ((penultima (by omega) hb hx hy).mp ho)

#print axioms junta
#print axioms alejada
#print axioms hueco
#print axioms solapa
#print axioms penultima
#print axioms encontro
end
end Baile.Solape
