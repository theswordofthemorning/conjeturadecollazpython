import ColaCeros
import SeisPesos

/- Ancho mínimo de una familia que pasa íntegramente la criba hasta
   una fecha de salto del umbral. No se afirma que contenga un mínimo. -/
namespace CasillasAbiertas
open Letras Reinicios Salidas
open scoped Classical
variable {r t k n i : ℕ} {f : Ficha}

def Plena (r n k t : ℕ) : Prop :=
  ∀ q, ciclo r (t + 2^k*q) n ≠ none

def especial (r : ℕ) := peso 16 r = 11 ∧ (inicial r).a = false

theorem prolonga (r t k q : ℕ) :
    ciclo r (t+2^k*q) k = ciclo r t k := by
  rw [←sobra,Nat.add_mul_mod_self_left,sobra]

theorem hijo (ht : t<2^k) (r : ℕ) (b : Bool) :
    ∃ d<2, letra r (t+2^k*d) k=b ∧ t+2^k*d<2^(k+1) := by
  rw [pow_succ]
  by_cases e : letra r t k=b
  · exact ⟨0,by decide,by simpa using e,by simp; omega⟩
  refine ⟨1,by decide,?_,by rw [mul_one];omega⟩
  rw [mul_one,cambia]
  cases h : letra r t k <;> cases b <;> simp_all

theorem elige (ht : t<2^k) (e : ciclo r t k = some f) (b : Bool) :
    ∃ u<2^(k+1), ciclo r u (k+1)=Letras.paso (16+k) f b := by
  obtain ⟨d,_,h,hd⟩ := hijo ht r b
  exact ⟨_,hd,by rw [ciclo,prolonga,e,h];rfl⟩

theorem alza (hw : 11≤peso 16 r) (k : ℕ) :
    ∃ t<2^(k+1), ∃ f, ciclo r t (k+1)=some f ∧
      f.w=peso 16 r+(k+1) ∧ f.a=false ∧ (f.pide=true ↔ especial r) := by
  induction k with
  | zero =>
    obtain ⟨t,ht,e⟩ := elige (t:=0) (k:=0) (r:=r) (f:=inicial r)
      (by decide) rfl true
    rw [Letras.paso,ite_eq_right (by simp)] at e
    refine ⟨t,ht,_,e,rfl,by simp [mueve],?_⟩
    unfold especial
    have h : peso 16 r ≤ umbral 16 ↔ peso 16 r = 11 := by unfold umbral;omega
    simp [exige,inicial,h,and_comm]
  | succ k ih =>
    obtain ⟨t,ht,f,e,ef,ea,ep⟩ := ih
    obtain ⟨u,hu,a⟩ := elige ht e true
    rw [Letras.paso,ite_eq_right (by simp)] at a
    refine ⟨u,hu,_,a,?_,by simp [mueve],?_⟩
    · simp [ef,Nat.add_assoc]
    · have hg : ¬ f.w ≤ umbral (16+(k+1)) := by unfold umbral;omega
      simpa [exige,hg,ea] using ep

theorem ultimo (h : 11≤peso 16 r) (hk : 2≤k) :
    ∃ t<2^(k+1), ∃ f, ciclo r t (k+1)=some f ∧
      f.w=peso 16 r+k ∧ f.a=false ∧ f.pide=false := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1+1 := ⟨k-2,by omega⟩
  obtain ⟨t,ht,f,e,ef,ea,_⟩ := alza h i
  obtain ⟨u,hu,he⟩ := elige ht e false
  have hw : ¬f.w < umbral (16+(i+1)+1) := by unfold umbral; omega
  rw [Letras.paso,ite_eq_right (by simp [hw,ea])] at he
  obtain ⟨v,hv,a⟩ := elige hu he true
  rw [Letras.paso,ite_eq_right (by simp)] at a
  refine ⟨v,hv,_,a,?_,by simp [mueve],?_⟩
  · simp [ef,Nat.add_assoc]
  · simp [mueve,ea]

theorem libre (e : ciclo r t k=some f) (hn : k≤n)
    (ha : f.pide=false) (hw : ∀ i, k ≤ i → i < n → umbral (16+i) < f.w) :
    ∃ g, ciclo r t n=some g ∧ f.w≤g.w ∧ g.pide=false := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨_,e,le_rfl,ha⟩
  | succ j hj ih =>
    obtain ⟨g,eg,lew,hp⟩ := ih (fun i lo lt => hw i lo (by omega))
    have b := hw j hj (by omega)
    have h1 : exige (16+j) g=false := by simp [exige,hp,show ¬g.w≤umbral (16+j) by omega]
    have h2 := (salto_umbral (16+j)).2
    rw [ciclo,eg,Option.bind_some,Letras.paso,ite_eq_right (by
      simp [h1,show ¬g.w<umbral (16+j+1) by omega])]
    refine ⟨_,rfl,?_,by simp [h1]⟩
    exact le_trans lew (Nat.le_add_right _ _)

theorem reserva (e : ciclo r t k=some f) (hn : k≤n)
    (ha : f.pide=false) (hw : ∀ i, k ≤ i → i < n → umbral (16+i) < f.w) :
    Plena r n k t := by
  intro q
  obtain ⟨g,hg,_⟩ := libre ((prolonga r t k q).trans e) hn ha hw
  simp [hg]

theorem vigente (p : Plena r n k t) (hn : k≤n) :
    ∃ g, ciclo r t k = some g := by
  cases e : ciclo r t k with
  | some g => exact ⟨_,rfl⟩
  | none =>
    have b := p 0
    simp only [mul_zero,add_zero] at b
    exact absurd (ColaCeros.persiste e hn) b

theorem par (p : Plena r n k t) (ht : t<2^k) (hn : k<n)
    (e : ciclo r t k=some f) :
    ∃ u<2^(k+1), Plena r n (k+1) u ∧ ∃ g, ciclo r u (k+1)=some g ∧
      g.w=f.w ∧ umbral (16+(k+1)) ≤ f.w ∧
      (f.pide=true → f.a=false ∧ g.pide=true ∧ g.a=true) := by
  obtain ⟨d,_,h,hd⟩ := hijo ht r false
  have ep : Plena r n (k+1) (t+2^k*d) := by
    intro q
    rw [show t+2^k*d+2^(k+1)*q=t+2^k*(d+2*q) by ring]
    exact p _
  obtain ⟨g,hg⟩ := vigente ep hn
  refine ⟨_,hd,ep,g,hg,?_⟩
  rw [ciclo,prolonga,e,h,Option.bind_some,Letras.paso] at hg
  split at hg
  · contradiction
  next h =>
    have hw : umbral (16+(k+1)) ≤ f.w := by
      rw [← Nat.add_assoc]
      exact le_of_not_gt (fun hw => h ⟨rfl, .inl hw⟩)
    injection hg with hg
    subst g
    refine ⟨rfl,hw,?_⟩
    intro a
    have b : f.a=false := by
      cases hh : f.a
      · rfl
      · exact absurd ⟨rfl,.inr ⟨hh,by simp [exige,a]⟩⟩ h
    simp [b,mueve,exige,a]

theorem necesita {t k : ℕ} {f : Ficha} (p : Plena r n k t) (ht : t<2^k) (hn : k<n)
    (e : ciclo r t k=some f) : umbral (16+n) ≤ f.w := by
  obtain ⟨u,hu,pc,g,eg,eq,hw,_⟩ := par p ht hn e
  by_cases en : k+1=n
  · rwa [en] at hw
  · rw [←eq]
    exact necesita pc hu (by omega) eg
termination_by n-k

theorem limpio (p : Plena r n k t) (ht : t<2^k) (hn : k+2≤n)
    (e : ciclo r t k=some f) : f.pide=false := by
  obtain ⟨u,hu,pc,g,eg,_,_,hp⟩ := par p ht (by omega) e
  obtain ⟨_,_,_,_,_,_,_,hq⟩ := par pc hu (by omega) eg
  cases hh : f.pide
  · rfl
  · obtain ⟨_,a,b⟩ := hp hh
    obtain ⟨c,_⟩ := hq a
    simp [b] at c

theorem cota (e : ciclo r t k=some f) :
    f.w ≤ peso 16 r+k ∧
      (f.w=peso 16 r+k → especial r → 0<k → f.pide=true ∧ f.a=false) := by
  induction k generalizing f with
  | zero =>
    simp [ciclo] at e
    subst f
    simp [inicial]
  | succ k ih =>
    rw [ciclo] at e
    cases eq : ciclo r t k with
    | none => simp [eq] at e
    | some g =>
      obtain ⟨le,form⟩ := ih eq
      rw [eq,Option.bind_some,Letras.paso] at e
      split at e
      · contradiction
      injection e with e
      subst f
      cases hh : letra r t k
      · simp
        omega
      simp [mueve]
      refine ⟨by omega,?_⟩
      intro a b
      by_cases hk : k=0
      · subst k
        simp [ciclo] at eq
        subst g
        have c := b.2
        simp [inicial] at c
        simp [exige,c,inicial,b.1,umbral]
      · obtain ⟨h1,h2⟩ := form (by omega) b (by omega)
        simp [exige,h1,h2]

def Minima (r n d : ℕ) : Prop :=
  (∃ t<2^d, Plena r n d t) ∧ ∀ b<d, ∀ t<2^b, ¬ Plena r n b t

theorem basica (hr : r∈Raices.padres) : 11≤peso 16 r ∧ peso 16 r≤16 := by
  rw [Raices.padres, List.mem_toFinset] at hr
  have a := Destino.seis hr
  exact ⟨a.1,a.2.1⟩

theorem minima (hr : r∈Raices.padres) (hk : 2≤k) (hn : k+2≤n)
    (he : umbral (16+n)=peso 16 r+k)
    (hs : umbral (16+(n-1)) < umbral (16+n)) :
    Minima r n (if especial r then k+1 else k) := by
  have h := (basica hr).1
  have hw (i : ℕ) (hi : i<n) : umbral (16+i)<peso 16 r+k := by
    unfold umbral at *
    omega
  constructor
  · split
    · obtain ⟨u,hu,g,eg,we,_,a⟩ := ultimo h hk
      exact ⟨u,hu,reserva eg (by omega) a (fun i _ hi => we.symm ▸ hw i hi)⟩
    next ne =>
      obtain ⟨u,hu,g,eg,we,_,a⟩ := alza h (k-1)
      rw [Nat.sub_add_cancel (show 1≤k by omega)] at hu eg we
      have hp : g.pide=false := by simp_all
      exact ⟨u,hu,reserva eg (by omega) hp (fun i _ hi => we.symm ▸ hw i hi)⟩
  · intro b lb t ht p
    have hb : b≤k := by split at lb <;> omega
    obtain ⟨g,eg⟩ := vigente p (by omega)
    have low := necesita p ht (by omega) eg
    obtain ⟨le,caso⟩ := cota eg
    split at lb
    · next es =>
        have e := (caso (by omega) es (by omega)).1
        have z := limpio p ht (by omega) eg
        simp [e] at z
    · omega

theorem corte (hr : r∈Raices.padres) :
    Minima r 373 (if especial r then (246-peso 16 r)+1 else 246-peso 16 r) := by
  obtain ⟨lo,hi⟩ := basica hr
  apply minima hr (by omega) (by omega)
  · unfold umbral
    omega
  · decide

theorem cota_plazo (hr : r∈Raices.padres) (hd : 3≤k) (hn : k≤n)
    (hs : 4961*(16+n)<7863*(k+9)) : ∃ t<2^k, Plena r n k t := by
  have h := (basica hr).1
  obtain ⟨t,ht,g,eg,ew,_,ep⟩ := ultimo h (k:=k-1) (by omega)
  rw [Nat.sub_add_cancel (show 1≤k by omega)] at ht eg
  refine ⟨t,ht,reserva eg hn ep ?_⟩
  intro i _ hi
  unfold umbral
  omega

theorem algun_superviviente (hr : r∈Raices.padres) (n : ℕ) :
    ∃ t<2^n, ciclo r t n ≠ none := by
  cases n with
  | zero => exact ⟨0,by decide,by simp [ciclo]⟩
  | succ d =>
    obtain ⟨t,ht,g,e,_⟩ := alza (basica hr).1 d
    exact ⟨_,ht,by simp [e]⟩

end CasillasAbiertas

#print axioms CasillasAbiertas.minima
#print axioms CasillasAbiertas.corte
#print axioms CasillasAbiertas.cota_plazo
#print axioms CasillasAbiertas.algun_superviviente
