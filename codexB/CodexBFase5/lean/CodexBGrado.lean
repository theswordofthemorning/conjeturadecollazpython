import CodexBArbol

/- Codex B · Contar las filas de un extremo menor fijo. Las pares son V.
   Se conservan el peso w y una corrección en cada extremo. -/
namespace CodexBGrado
open Salidas Reinicios Cota CodexBIdentidad CodexBVisita CodexBFila CodexBArbol
variable {x n h i j : ℕ}

def tiempos (x h : ℕ) := (Finset.range h).filter (fun i => Sitio (iterar i x))
def cantidad (x h : ℕ) := (tiempos x h).card
def filas (x h : ℕ) := (tiempos x h).image (fun i => clave (iterar i x))
def delta (t : ℕ) := 2-t%3
def impares (x h : ℕ) := ∑ i ∈ Finset.range h, (if iterar i x%6=1 then 1 else 0 : ℕ)
def uves (x h : ℕ) := ∑ i ∈ Finset.range h, (if iterar i x%3=2 then 1 else 0 : ℕ)

theorem tiempo : i ∈ tiempos x h ↔ i<h ∧ Sitio (iterar i x) := by
  simp [tiempos]

theorem mem (p : 0<x) (a : Primera x h) : n ∈ filas x h ↔ Da x n := by
  rw [da_iff p a,filas,Finset.mem_image]
  constructor
  · rintro ⟨i,q,rfl⟩
    obtain ⟨l,b⟩ := tiempo.mp q
    obtain ⟨r,s⟩ := vuelta b
    exact ⟨r,_,l,s.symm⟩
  rintro ⟨k,i,j,l⟩
  exact ⟨i,tiempo.mpr ⟨j,by rw [l];exact (ida k).1⟩,by rw [l];exact (ida k).2.1⟩

theorem exacto (p : 0<x) (a : Primera x h) :
    (filas x h).card=cantidad x h := by
  unfold filas cantidad
  apply Finset.card_image_of_injOn
  intro i b j c e
  obtain ⟨u,v⟩ := tiempo.mp b
  obtain ⟨w,t⟩ := tiempo.mp c
  have g := congrArg sitio e
  change sitio (clave (iterar i x))=sitio (clave (iterar j x)) at g
  rw [(vuelta v).2,(vuelta t).2] at g
  exact distintos p a u w g

theorem suma (x h : ℕ) : cantidad x h =
    ∑ i ∈ Finset.range h, (if Sitio (iterar i x) then 1 else 0 : ℕ) := by
  simp [cantidad,tiempos]

theorem partes (x h : ℕ) : cantidad x h=impares x h+uves x h := by
  rw [suma,impares,uves,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Sitio
  split_ifs <;> omega

theorem solo_v (p : 0<x) (a : Primera x h) :
    ((filas x h).filter (fun n => n%2=0)).card=uves x h := by
  let indices := (Finset.range h).filter (fun i => iterar i x%3=2)
  have e : ((filas x h).filter (fun n => n%2=0)) =
      indices.image (fun i => clave (iterar i x)) := by
    ext n
    rw [Finset.mem_filter,filas,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,b,rfl⟩,l⟩
      obtain ⟨q,r⟩ := tiempo.mp b
      unfold Sitio at r
      unfold clave at l
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr q,by split at l <;> omega⟩,rfl⟩
    rintro ⟨i,b,rfl⟩
    obtain ⟨q,r⟩ := Finset.mem_filter.mp b
    exact ⟨⟨i,tiempo.mpr ⟨Finset.mem_range.mp q,Or.inl r⟩,rfl⟩,
      by unfold clave;split <;> omega⟩
  rw [e,Finset.card_image_of_injOn]
  · simp [indices,uves]
  intro i b j c d
  obtain ⟨u,v⟩ := Finset.mem_filter.mp b
  obtain ⟨w,t⟩ := Finset.mem_filter.mp c
  apply distintos p a (Finset.mem_range.mp u) (Finset.mem_range.mp w)
  change clave (iterar i x)=clave (iterar j x) at d
  unfold clave at d
  split_ifs at d <;> omega

theorem contribucion (y : ℕ) (p : y%3≠0 ∨ y%2=1) :
    2*(if Sitio y then 1 else 0)+delta y =
      1+y%2+delta (T y)+(if y%6=1 then 1 else 0) := by
  unfold Sitio delta T
  split_ifs <;> omega

theorem identidad (p : x%2=1) (i : ℕ) :
    2*cantidad x i+delta x = i+peso i x+delta (iterar i x)+impares x i := by
  rw [suma,impares]
  induction i with
  | zero => simp [peso,iterar]
  | succ i ih =>
    have b : iterar i x%3≠0 ∨ iterar i x%2=1 := by
      cases i with
      | zero => exact Or.inr p
      | succ d => exact Or.inl (trito p d)
    have c := contribucion _ b
    rw [Finset.sum_range_succ,Finset.sum_range_succ,CodexBVisita.paso,sumaPeso]
    rw [show peso 1 (iterar i x)=iterar i x%2 by simp [peso]]
    omega

theorem ley (p : x%2=1) (i : ℕ) :
    2*uves x i+impares x i+delta x=i+peso i x+delta (iterar i x) := by
  have h := identidad p i
  rw [partes] at h
  omega

theorem cotas (p : x%2=1) (i : ℕ) :
    i+peso i x≤2*cantidad x i+2 ∧ cantidad x i≤i := by
  have h := identidad p i
  have j : (tiempos x i).card ≤ (Finset.range i).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_range] at j
  unfold delta at h
  exact ⟨by omega,j⟩

theorem muchas (a : Raices.Minimo x) (g : 1<x) (b : 0<i) :
    243*i<298*(cantidad x i+1) := by
  have h := Raices.pendiente a g b
  have j := (cotas (CodexBEntrada.cumple a).1 i).1
  omega

end CodexBGrado

#print axioms CodexBGrado.mem
#print axioms CodexBGrado.exacto
#print axioms CodexBGrado.solo_v
#print axioms CodexBGrado.identidad
#print axioms CodexBGrado.ley
#print axioms CodexBGrado.muchas
