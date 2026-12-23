import CodexBFranja

/- Codex B · Un extremo de cada capa se calcula indistintamente
   por la primera altura alcanzada o por las entradas a las cimas. -/
namespace CodexBMinimoFranja
open Salidas CodexBCima CodexBPrimerExceso CodexBFranja
variable {x p k j b : ℕ}

def LlegaAlto (k x : ℕ) := 0<x ∧ ∃ i, 2^k≤ iterar i x

theorem primero (h : LlegaAlto k x) (l : x<2^k) :
    ∃ z, 0<z ∧ z<2^k ∧ z%2=1 ∧ 2^k≤T z ∧
      ∃ i, iterar i x=z ∧ ∀ j< i, iterar j x<2^k := by
  let n := Nat.find h.2
  have u : 2^k≤ iterar n x := Nat.find_spec h.2
  have t : ∀ i<n, iterar i x<2^k := fun i w=>lt_of_not_ge (Nat.find_min h.2 w)
  have p : 0<n := by by_contra! g;rw [show n=0 by omega,iterar] at u;omega
  obtain ⟨i,q⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [q,CodexBVisita.paso] at u
  have r := t i (by omega)
  refine ⟨_,BasesPadres.positivo i _ h.1,r,?_,u,i,rfl,fun j g=>t j (by omega)⟩
  unfold T at u
  split at u <;> omega

theorem franja (h : LlegaAlto k x) (l : x<2^k) :
    ∃ P, Franja k P ∧ Sale (P-1) x P := by
  obtain ⟨z,_,a,q,g,i,r,t⟩ := primero h l
  obtain ⟨s,v⟩ := correcta (T z)
  have y : Sube z (cima (T z)) := .mas q s
  have f := g.trans (orden s)
  have d : 0<2^k := by positivity
  have e := cima_alta q y v
  refine ⟨_,⟨f,CodexBFranja.tope y (by rw [pow_succ];omega),e⟩,?_⟩
  apply desde (i:=i) (fun j m=>by have := t j m;omega)
  rw [r]
  have u := CodexBFranja.sale (b:=cima (T z)-1) (x:=z) (by
    rw [Nat.sub_add_cancel (by omega : 1≤cima (T z))]
    exact y)
  unfold CodexBArbolCima.Zona at u
  rwa [Nat.sub_add_cancel (by omega : 1≤cima (T z))] at u

theorem existe (k : ℕ) : ∃ x, LlegaAlto k x := by
  exact ⟨2^k,by positivity,0,le_rfl⟩

noncomputable def minimo (k : ℕ) := by
  classical
  exact Nat.find (existe k)

theorem dato (k : ℕ) : LlegaAlto k (minimo k) := by
  classical
  exact Nat.find_spec (existe k)

theorem cota (h : LlegaAlto k x) : minimo k≤x := by
  classical
  exact Nat.find_min' (existe k) h

theorem mono {a : ℕ} (h : a≤k) : minimo a≤minimo k := by
  obtain ⟨p,i,l⟩ := dato k
  exact cota ⟨p,i,(Nat.pow_le_pow_right (by decide) h).trans l⟩

theorem interior (p : 0<k) : minimo k<2^k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [pow_succ]
  have v : 0<2^a := by positivity
  apply lt_of_le_of_lt (cota (x:=2^a*2-1) _) (by omega)
  refine ⟨by omega,1,?_⟩
  rw [pow_succ]
  change _ ≤ T _
  unfold T
  split <;> omega

theorem de_lider (u : Franja k p) (h : Fisico p x) : minimo k≤x := by
  obtain ⟨i,l,_⟩ := hasta h.2.2.1
  exact cota ⟨h.1,i,by rw [l];exact u.1⟩

theorem aparece (h : 0<k) : ∃ P, Franja k P ∧ Fisico P (minimo k) := by
  have t := dato k
  have l := interior h
  obtain ⟨P,u,f⟩ := franja t l
  have a := u.1
  obtain ⟨x,w,q⟩ := lider t.1 (by omega) f
  have := de_lider u w
  exact ⟨P,u,le_antisymm q this ▸ w⟩

theorem caracterizacion (h : 0<k) :
    x=minimo k ↔ (∃ P, Franja k P ∧ Fisico P x) ∧
      ∀ Q y, Franja k Q → Fisico Q y → x≤y := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact ⟨aparece h,fun _ _=>de_lider⟩
  rintro ⟨⟨P,g,f⟩,w⟩
  obtain ⟨Q,v,r⟩ := aparece h
  exact le_antisymm (w _ _ v r) (de_lider g f)

end CodexBMinimoFranja

#print axioms CodexBMinimoFranja.franja
#print axioms CodexBMinimoFranja.mono
#print axioms CodexBMinimoFranja.aparece
#print axioms CodexBMinimoFranja.caracterizacion
