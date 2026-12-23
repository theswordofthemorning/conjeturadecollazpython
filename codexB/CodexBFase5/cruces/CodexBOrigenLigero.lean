import CodexBSemillaLigera

/- Codex B · Cada bit de partida representa una progresión infinita
   de salidas en la fecha 16 de un único padre admisible. -/
namespace CodexBOrigenLigero
open Salidas (iterar)
open Reinicios (peso)
open CodexBMapaDeBits
open CodexBPuestoLigero (vale puesto ligero)
open CodexBSemillaLigera
open CodexBResiduoTrazo (avanza modulo)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
attribute [local irreducible] tabla arbol11 arbol12 s11 s12 base

def da (n x : ℕ) := ∀ z i, z ≡ i [MOD n] → x.testBit i=true → puesto 0 z
variable {m p i n x y z : ℕ} {a : Mapa ℕ}

theorem semilla (l : p≤12) : da (3^(2+p)) (pinta (ofrece p) 0 a) := by
  intro z i e h
  obtain ⟨r,f⟩ := origen h
  unfold ofrece at f
  split at f
  · rename_i g
    rw [Bool.and_eq_true,beq_iff_eq,tabla_ok] at g
    have w := lee_lista g.1
    have b : r<modulo 16 2 := (CodexBTachaPadres.padres.2 _ w).2
    have t : i<3^(2+p) := by
      rw [←Option.some.inj f,←g.2,add_comm,pow_add]
      exact CodexBResiduoTrazo.tamano b
    have j := Eq.trans e (Nat.mod_eq_of_lt t)
    let y := r+modulo 16 2*(z/3^(2+p))
    have u : y%589824=r := by
      change (r+589824*(z/3^(2+p)))%589824=r
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show r<589824 from b)]
    have d : ligero y := ⟨by rw [CodexBEncuentroDieciseis.viajero,u];exact w,
      by rw [u,g.2];exact l⟩
    refine ⟨y,d,0,le_rfl,?_⟩
    dsimp only [y]
    rw [(avanza r 16 2 _).1,g.2,Option.some.inj f,←j,Nat.mod_add_div]
  contradiction

theorem une (u : da n x) (v : da n y) : da n (x ||| y) := by
  intro z i h a
  rw [Nat.testBit_or,Bool.or_eq_true] at a
  exact a.elim (u _ _ h) (v _ _ h)

theorem quita (p : n∣m) (u : da n x) (h : z ≡ i [MOD n])
    (a : m ≤ i) (b : x.testBit (i-m)=true) : puesto 0 z := by
  apply u _ _ _ b
  obtain ⟨t,rfl⟩ := p
  exact h.trans (show i ≡ i-n*t [MOD n] from
    (congrArg (·%n) (Nat.sub_add_cancel a)).symm.trans (Nat.add_mul_mod_self_left _ _ _))

theorem repite (u : da n x) : da (3*n) (copia n x) := by
  intro z i h a
  have f := h.of_dvd (dvd_mul_left n 3)
  simp only [copia,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at a
  rcases a with (a|⟨l,a⟩)|⟨l,a⟩
  · exact u z i f a
  · exact quita (dvd_refl _) u f l a
  exact quita (dvd_mul_left n 2) u f l a

theorem correcta : vale M 0 base := by
  have s : da M base := by
    rw [base_ok,inicial,once_ok,doce_ok]
    exact repite (repite (une (repite (semilla (by decide : 11≤12))) (semilla (le_refl 12))))
  intro z h
  exact s z (z%M) (Nat.mod_mod z M).symm h

end CodexBOrigenLigero
#print axioms CodexBOrigenLigero.correcta
