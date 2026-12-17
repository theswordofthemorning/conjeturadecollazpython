/- Vecinos con relojes libres, dos horizontes de bajada fijos y
   propagación de la frontera de una misma clase de encuentro. -/
import TablasLazos
import TablaOnce

namespace VecinasLazo
open Salidas Copa Banda UnaClase IndiceOnce BandaLazo
variable {q a b x y Y : Nat}

def Vecinas (m r : Nat) := ∀ q, q%m=r → Junta (4*q-2) (4*q-1)

theorem previa (p : 0<q) : Junta (4*q-2) (2*q-1) := by
  refine ⟨1,0,?_⟩
  exact paso (x:=4*q-2) (2*q-1) (by omega)

theorem par (p : 0<q) : Junta (4*q-2) (4*q-1) ↔ Pregunta q := by
  unfold Pregunta Une
  rw [show 2*(2*q)-1=4*q-1 by omega]
  exact ⟨fun h => TresUnos.trans (SaltoTrece.vuelta (previa p)) h,
    fun h => TresUnos.trans (previa p) h⟩

theorem traducir {m r : Nat} (hr : 0<r) : Hip m r ↔ Vecinas m r := by
  have pos : ∀ q, q%m=r → 0<q := by
    intro q h
    cases q with
    | zero => simp at h; omega
    | succ => omega
  exact ⟨fun h q e => (par (pos q e)).mpr (h q (pos q e) e),
    fun h q p e => (par p).mp (h q e)⟩

theorem original : Todas ↔ Vecinas 12 11 := by
  refine ⟨fun t q h => reunion t (by omega) (by omega),?_⟩
  intro h
  apply IndiceOnce.Franja.criterio.mpr
  exact fun K => ⟨K, Nat.le_refl _,fun q r _ _ => (par (by omega)).mp (h q r)⟩

theorem tres : (Todas ↔ Vecinas 72 11) ∧ (Todas ↔ Vecinas 72 59) ∧
    (Todas ↔ Vecinas 24 19) :=
  ⟨Caso72_11.criterio.trans (traducir (by decide)),
   Caso72_59.criterio.trans (traducir (by decide)),
   Caso24_19.criterio.trans (traducir (by decide))⟩

def BajaCinco (m : Nat) :=
  m<iterar 1 m ∧ m<iterar 2 m ∧ m<iterar 3 m ∧ m<iterar 4 m ∧ iterar 5 m<m

theorem cinco (r : q%8=3) (p : 11≤q) :
    let u := (3*q-1)/8
    iterar 4 (4*q-2)=2*u ∧ iterar 4 (4*q-1)=9*(2*u)+2 ∧
    iterar 5 (4*q-2)=u ∧ iterar 5 (4*q-1)=9*u+1 ∧
    T (4*q-2)<4*q-2 ∧ BajaCinco (4*q-1) := by
  let u := (3*q-1)/8
  have eq : 8*u=3*q-1 := by unfold u; omega
  have l := paso (x:=4*q-2) (2*q-1) (by omega)
  have l2 := paso (x:=2*q-1) (8*u) (by omega)
  have l3 := paso (x:=8*u) (4*u) (by omega)
  have l4 := paso (x:=4*u) (2*u) (by omega)
  have l5 := paso (x:=2*u) u (by omega)
  have d := paso (x:=4*q-1) (6*q-1) (by omega)
  have d2 := paso (x:=6*q-1) (9*q-1) (by omega)
  have d3 := paso (x:=9*q-1) (12*u+1) (by omega)
  have d4 := paso (x:=12*u+1) (18*u+2) (by omega)
  have d5 := paso (x:=18*u+2) (9*u+1) (by omega)
  simp only [BajaCinco,iterar,l,l2,l3,l4,l5,d,d2,d3,d4,d5]
  unfold u at *
  omega

theorem mover {i j : Nat} (l : iterar i a=x) (r : iterar j b=y) :
    Junta a b ↔ Junta x y := by
  have p : Junta a x := ⟨i,0,l⟩
  have t : Junta b y := ⟨j,0,r⟩
  exact ⟨fun h => TresUnos.trans (SaltoTrece.vuelta p) (TresUnos.trans h t),
    fun h => TresUnos.trans p (TresUnos.trans h (SaltoTrece.vuelta t))⟩

theorem nueve : Todas ↔ ∀ u, u%9=7 → Junta u (9*u+1) := by
  refine ⟨fun t u e => reunion t (by omega) (by omega),?_⟩
  intro h
  apply tres.2.2.mpr
  intro q r
  have w := cinco (q:=q) (by omega) (by omega)
  exact (mover w.2.2.1 w.2.2.2.1).mpr (h _ (by omega))

def Color (b a : Nat) := Junta b (2*a-1)

theorem constante (b M : Nat) : PasosLazo.Respeta (Color b) M :=
  fun {_ _} h => ⟨fun p => TresUnos.trans p (PersistenciaTecho.reunion h),
    fun p => TresUnos.trans p (SaltoTrece.vuelta (PersistenciaTecho.reunion h))⟩

theorem borde (p : 0<q) (b : Nat) :
    Iguales (Color b) q ↔ (Junta b (4*q-2) ↔ Junta b (4*q-1)) := by
  have z : Junta b (2*q-1) ↔ Junta b (4*q-2) :=
    ⟨fun h => TresUnos.trans h (SaltoTrece.vuelta (previa p)),
      fun h => TresUnos.trans h (previa p)⟩
  unfold Iguales Color
  rw [z,show 2*(2*q)-1=4*q-1 by omega]

theorem mismaClase (p : 0<a) (e : 517*a≤768*Y) (g : ¬Junta (2*a-1) 1) :
    ∃ q, q%24=19 ∧ Y≤q ∧ q≤384*Y ∧
      ¬(Junta (2*a-1) (4*q-2) ↔ Junta (2*a-1) (4*q-1)) := by
  have b : ¬(Color (2*a-1) a ↔ Color (2*a-1) 1) :=
    fun h => g (h.mp (identidad a))
  obtain ⟨q,r,l,u,f⟩ := Bajar.frontera sube Bajar.baja (constante _ (2304*Y)) (Nat.le_refl _) p e b
  exact ⟨q,r,l,u,fun h => f ((borde (by omega) _).mpr h)⟩

theorem alcanza (z : ∀ q, q%24=19 → Y≤q → q≤384*Y → Junta (4*q-2) (4*q-1))
    (p : 0<a) (e : 517*a≤768*Y) : Junta (2*a-1) 1 := by
  apply Classical.byContradiction
  intro g
  obtain ⟨q,r,l,u,f⟩ := mismaClase p e g
  have h := z q r l u
  exact f ⟨fun j => TresUnos.trans j h,fun j => TresUnos.trans j (SaltoTrece.vuelta h)⟩

#print axioms original
#print axioms tres
#print axioms cinco
#print axioms nueve
#print axioms mismaClase
#print axioms alcanza
end VecinasLazo
