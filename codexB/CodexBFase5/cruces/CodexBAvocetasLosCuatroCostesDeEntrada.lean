import CodexBAvocetasUnaVueltaEnLosRestosUno

/- Codex B · R898 · Avocetas. Si falla la sustitución por q reducido, o falla el paso al representante impar o la reducción de q cruza un salto con respuestas distintas. Se proyectan esos fallos módulo D. -/
namespace CodexBAvocetasLosCuatroCostesDeEntrada
open Finset
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par Fase Piso)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {w D x y z n e k j H : ℕ} {f g : Fila} {S A B C : Finset ℕ}

open CodexBAvocetasElPrecioDeCambiarUnBit (dif toma dos tres triangulo tres_copias inyecta dos_potencias)

open CodexBAvocetasUnaVueltaEnLosRestosUno (unos ajenos representante mitad escala vuelta uno ajeno impar_D datos proyecta final colision)

def restos (D : ℕ) (f : Fila) := (ajenos D f).image fun x=>x%D

theorem reduce (e : 3∣D) (p : x%3≠0) (c : x<3*D) (r : x%D∉restos D f) :
    f x=f (x%D) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases t : x<D
    · rw [Nat.mod_eq_of_lt t]
    let y := x-D
    have a : x=D+y := by unfold y;omega
    have l : x%D=y%D := by rw [a,Nat.add_mod_left]
    have b : f y=f (D+y) := by
      by_contra h
      exact r (mem_image.mpr ⟨y,ajeno.mpr ⟨by omega,by omega,h⟩,l.symm⟩)
    rw [l] at r ⊢
    exact (congrArg f a).trans (b.symm.trans (ih y (by omega) (by omega) (by omega) r))

theorem cabe (j : ℕ) (S : Finset ℕ) (w : ℕ) :
    (toma (unos (3^(w+1))) (escala (3^(w+1)) j) S).card≤3*S.card := by
  apply tres_copias (a:=escala (3^(w+1)) j) (D:=3^w)
  · intro x p
    rw [←pow_succ']
    exact (uno.mp (mem_filter.mp p).1).1
  · intro x p y t
    exact colision (mem_filter.mp p).1 (mem_filter.mp t).1
  exact fun _ p=>(mem_filter.mp p).2

theorem entrada (u : Respeta f) (o : D%2=1) (e : 3∣D) (p : x∈unos D)
    (a : x∉ajenos D f) (b : escala D 0 x∉restos D f) :
    f x=f (escala D 0 x) := by
  obtain ⟨c,_,l,t⟩ := datos o p
  have r : f x=f (representante D x) := by
    unfold representante
    split
    · rfl
    obtain ⟨p₁,p₂⟩ := uno.mp p
    exact by_contra fun z=>a (ajeno.mpr ⟨by omega,by omega,z⟩)
  simp only [escala,pow_zero,one_mul] at b ⊢
  exact r.trans ((impar u c).trans (reduce e t l b))

theorem cuatro_costes (u : Respeta f) (w : ℕ) :
    (dif (unos (3^(w+1))) f (fun x=>f (escala (3^(w+1)) 0 x))).card≤
      4*(ajenos (3^(w+1)) f).card := by
  let D := 3^(w+1)
  have e : 3∣D := dvd_pow_self _ (by omega : w+1≠0)
  apply le_trans (b:=(ajenos D f).card+(toma (unos D) (escala D 0) (restos D f)).card)
  · apply dos
    intro x p
    obtain ⟨o,h⟩ := mem_filter.mp p
    by_cases a : x∈ajenos D f
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_filter.mpr
      ⟨o,by_contra fun b=>h (entrada u (impar_D _) e o a b)⟩)
  have g := cabe 0 (restos D f) w
  have z : (restos D f).card≤(ajenos D f).card := card_image_le
  unfold D at *
  omega

end CodexBAvocetasLosCuatroCostesDeEntrada
#print axioms CodexBAvocetasLosCuatroCostesDeEntrada.reduce
#print axioms CodexBAvocetasLosCuatroCostesDeEntrada.cabe
#print axioms CodexBAvocetasLosCuatroCostesDeEntrada.entrada
#print axioms CodexBAvocetasLosCuatroCostesDeEntrada.cuatro_costes
