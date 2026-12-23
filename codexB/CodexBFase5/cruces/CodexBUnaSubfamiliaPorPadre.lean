import CodexBTablaDeAislados

/- Codex B · Una subfamilia entera por padre, fijada de una
   vez, sirve para todos los destinos no divisibles por tres. -/
namespace CodexBUnaSubfamiliaPorPadre
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (P Padre)
open CodexBEntradaAislada (origen alcanza valido catorce libre)
open CodexBTablaDeAislados (verificadas metas)
open CodexBDesviosPorPadre (aplica atestigua)
open CodexBResiduoTrazo (avanza modulo)
open CodexBRedAmpliada (via)
open CodexBAisladoDeLasUves (aislado)
open CodexBPresupuestoDeRodeo (Via)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes metas
variable {r y t k n x j c : ℕ}

def paso := 2^12*3^2
def parte (r c y : ℕ) := ∃ n, y=P r (c+paso*n)
def sirve (r c n : ℕ) :=
  (∀ y, parte r c y → aislado y) ∧
  ∀ z, z%3≠0 → ∃ y, parte r c y ∧ Via (iterar 28 y) z n 2

theorem objetivo (p : Padre r) : ∃ t, valido r t ∧ alcanza r t 4649046134 := by
  have h := List.all_eq_true.mp verificadas.2.2 _ p
  rw [atestigua,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  rcases h with l|⟨g,f,b⟩
  · obtain ⟨t,v,a⟩ := catorce p l
    refine ⟨t,v,fun z q=>?_⟩
    obtain ⟨w,g,d⟩ := a _ q
    exact ⟨w,g,d.amplia (by decide) le_rfl⟩
  rw [beq_iff_eq] at b
  subst r
  exact ⟨_,aplica verificadas f p⟩

def posicion (r t j : ℕ) := P r t + modulo 16 4*j

theorem orden (p : Padre r) (l : t<9) (q : origen r t x) :
    ∃ j, x=posicion r t j ∧ ∀ y, origen r t y ↔ ∃ b, y=posicion r t b ∧ j ≡ b [MOD 4096] := by
  let m := modulo 16 4
  have base {v : ℕ} (g : origen r t v) : ∃ j, v=posicion r t j :=
    ⟨v/m,by unfold posicion;rw [←g.2.1];exact (Nat.mod_add_div _ _).symm⟩
  obtain ⟨j,rfl⟩ := base q
  have u := q.2.2
  rw [posicion,(avanza _ _ _ _).1] at u
  refine ⟨j,rfl,fun y=>?_⟩
  constructor
  · intro g
    obtain ⟨b,rfl⟩ := base g
    have w := g.2.2
    rw [posicion,(avanza _ _ _ _).1] at w
    have e : iterar 16 (P r t)+3^(4+peso 16 (P r t))*j ≡
        iterar 16 (P r t)+3^(4+peso 16 (P r t))*b [MOD 4096] := u.trans w.symm
    exact ⟨b,rfl,Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 4096 3).pow_right _) (e.add_left_cancel' _)⟩
  rintro ⟨b,rfl,e⟩
  have a : posicion r t b%m=P r t := by
    unfold posicion m
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (CodexBEntradaAislada.altura p l)]
  have v := (e.mul_left (3^(4+peso 16 (P r t)))).add_left (iterar 16 (P r t))
  refine ⟨⟨p,?_⟩,a,?_⟩
  · rw [←Nat.mod_mod_of_dvd _ (by decide : 589824∣m),a,(CodexBNudoDeV.dentro p t).2]
  rw [posicion,(avanza _ _ _ _).1]
  exact Eq.trans v.symm u

theorem indice (p : Padre r) (l : t<9) (q : origen r t x) :
    ∃ c<paso, ∀ y, origen r t y ↔ parte r c y := by
  obtain ⟨j,_,h⟩ := orden p l q
  have lt := Nat.mod_lt j (by decide : 0<4096)
  refine ⟨t+9*(j%4096),by unfold paso;omega,fun y=>?_⟩
  rw [h]
  constructor
  · rintro ⟨b,rfl,e⟩
    refine ⟨b/4096,?_⟩
    rw [show j%4096=b%4096 from e]
    have f := Nat.mod_add_div b 4096
    unfold posicion modulo P paso
    omega
  rintro ⟨a,rfl⟩
  exact ⟨j%4096+4096*a,by unfold posicion modulo P paso;ring,
    (Nat.mod_mod _ _).symm.trans (Nat.add_mul_mod_self_left _ _ _).symm⟩

theorem establece (p : Padre r) (v : valido r t) (g : alcanza r t n) :
    ∃ c<paso, sirve r c n := by
  obtain ⟨x,h,_⟩ := g 1 (by decide)
  obtain ⟨c,l,a⟩ := indice p v.1 h
  refine ⟨c,l,⟨fun y f=>libre v ((a _).mpr f),fun z q=>?_⟩⟩
  obtain ⟨y,t,e⟩ := g _ q
  exact ⟨y,(a _).mp t,e⟩

theorem fija (p : Padre r) : ∃ c<paso, sirve r c 4649046134 := by
  obtain ⟨_,h,g⟩ := objetivo p
  exact establece p h g

theorem padre (p : Padre r) (g : parte r c y) : CodexBNudoDeV.En r y := by
  obtain ⟨_,rfl⟩ := g
  exact CodexBNudoDeV.dentro p _

end CodexBUnaSubfamiliaPorPadre
#print axioms CodexBUnaSubfamiliaPorPadre.objetivo
#print axioms CodexBUnaSubfamiliaPorPadre.orden
#print axioms CodexBUnaSubfamiliaPorPadre.indice
#print axioms CodexBUnaSubfamiliaPorPadre.fija
