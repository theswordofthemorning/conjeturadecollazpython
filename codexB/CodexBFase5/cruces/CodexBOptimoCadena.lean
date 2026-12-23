import CodexBExcesoPar

/- Codex B · Un solo origen que alcanza el peso mínimo por viajero.
   De él parten todos los empates en pares mediante inversas impares
   consecutivas. Las fechas del visitante no tienen tope previo. -/
namespace CodexBOptimoCadena
open Salidas Reinicios CodexBDatosCadena CodexBPrefijoCadena CodexBCuotaCadena
open CodexBCadenaAguda CodexBExcesoPar CodexBDosPares CodexBTrazo
attribute [local irreducible] T iterar peso
variable {x j c d y z u v q : ℕ}

structure Regla (x j c : ℕ) : Prop where
  grande : 27≤x
  rango : 2≤c ∧ c≤5
  ajuste : ∀ v, Origen x j c v → Ajuste x c v
  peso_min : ∀ y d, Visita x j y d → peso j x+2≤peso d y
  tope : ∀ y d, Visita x j y d → peso d y≤peso j x+delta c → pares d y≤pares j x+c

def Principal (x j c z : ℕ) := ∃ u, Origen x j c u ∧ Rama u z (cuota c)

theorem impar (a : Regla x j c) : Impar x j c :=
  fun u g=>(CodexBAlzaCadena.datos (a.ajuste u g)).1

theorem nueve (t : Rama u z (cuota c)) : 9∣u+1 :=
  dvd_trans (Nat.pow_dvd_pow 3 (dos c)) ((posibles _ _).mp ⟨z,t⟩)

theorem unico (a : Regla x j c) (g : Principal x j c y) (h : Principal x j c z) : y=z := by
  obtain ⟨u,b,s⟩ := g
  obtain ⟨v,t,l⟩ := h
  have e := CodexBAlzaCadena.unica (a.ajuste _ b) (a.ajuste _ t) (nueve s) (nueve l)
  exact igual (e ▸ s) l

theorem pares_min (a : Regla x j c) (g : Visita x j y d) :
    pares j x+c≤pares d y := limite (impar a) g (a.peso_min y d g)

theorem baja (a : Regla x j c) (g : Empata x j c y d) :
    ∃ z q, Principal x j c z ∧ Rama z y q ∧ d=j+c+delta c+q := by
  obtain ⟨i,u,e,p,h⟩ := quita (impar a) g (a.peso_min y d g.1)
  have f := (umbral a.grande a.rango (a.ajuste _ p) h).mp g.1.2.1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le f
  obtain ⟨z,s,t⟩ := divide h
  exact ⟨z,q,⟨u,p,s⟩,t,by unfold delta;omega⟩

theorem sube (a : Regla x j c) (g : Principal x j c z) (h : Rama z y q) :
    Empata x j c y (j+c+delta c+q) := by
  obtain ⟨u,p,v⟩ := g
  have t := a.ajuste u p
  have w := (CodexBAlzaCadena.datos t).1
  have l := (CodexBCadenaAguda.datos h).2.2.trans_lt (primera a.grande a.rango t v)
  rw [delta,show j+c+(2+cuota c)+q=j+c+2+(cuota c+q) by omega]
  exact pon p (pega v h) l (by omega)

theorem cadena (a : Regla x j c) :
    Empata x j c y d ↔ ∃ z q, Principal x j c z ∧ Rama z y q ∧ d=j+c+delta c+q := by
  refine ⟨baja a,?_⟩
  rintro ⟨z,q,g,h,rfl⟩
  exact sube a g h

theorem principal (a : Regla x j c) (g : Principal x j c z) :
    Empata x j c z (j+c+delta c) :=
  sube (q:=0) a g ⟨z+1,by simp,by simp⟩

theorem cuentas (g : Empata x j c y d) :
    d+peso j x=j+c+peso d y := by
  have b := cota d y
  have e := cota j x
  have h := g.2
  unfold pares at h
  omega

theorem rigida (a : Regla x j c) :
    (Visita x j y d ∧ peso d y≤peso j x+delta c) ↔
      Principal x j c y ∧ d=j+c+delta c := by
  constructor
  · rintro ⟨g,p⟩
    have e : Empata x j c y d := ⟨g,le_antisymm (a.tope y d g p) (pares_min a g)⟩
    obtain ⟨z,q,t,h,l⟩ := baja a e
    have v := cuentas e
    have u : q=0 := by omega
    subst q
    obtain ⟨b,f,m⟩ := h
    simp only [pow_zero,one_mul] at f m
    exact ⟨(show z=y by omega) ▸ t,by omega⟩
  rintro ⟨t,rfl⟩
  have g := principal a t
  have u := cuentas g
  exact ⟨g.1,by omega⟩

theorem minimos (a : Regla x j c) (v : Visita x j y d) :
    peso j x+delta c≤peso d y ∧ pares j x+c≤pares d y ∧ j+c+delta c≤d := by
  have p := pares_min a v
  have w : peso j x+delta c≤peso d y := by
    by_contra! h
    obtain ⟨t,e⟩ := (rigida a).mp ⟨v,h.le⟩
    have s := cuentas (principal a t)
    rw [e] at h
    omega
  have b := cota d y
  have e := cota j x
  unfold pares at p ⊢
  exact ⟨w,p,by omega⟩

end CodexBOptimoCadena
#print axioms CodexBOptimoCadena.unico
#print axioms CodexBOptimoCadena.pares_min
#print axioms CodexBOptimoCadena.cadena
#print axioms CodexBOptimoCadena.rigida
#print axioms CodexBOptimoCadena.minimos
