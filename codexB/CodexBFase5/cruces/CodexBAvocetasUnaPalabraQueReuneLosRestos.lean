import CodexBAvocetasUnaLetraConCosteMedio

/- Codex B · R902 · Avocetas. Con w letras sobre tres símbolos, todos los restos 1 módulo tres por debajo de 3^(w+1) llegan al mismo destino. Se elige una palabra que cambia a lo sumo 13w veces el número de saltos fallidos. -/
namespace CodexBAvocetasUnaPalabraQueReuneLosRestos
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

open CodexBAvocetasElPrecioDeLasDuplicaciones (precio)

open CodexBAvocetasCadaDestinoRecibeTresEntradas (origenes queda suma)
variable {G : ℕ → ℕ}

open CodexBAvocetasUnaLetraConCosteMedio (coste elige)
variable {l : List ℕ}

def recorre (D : ℕ) : List ℕ → ℕ → ℕ
  | [] => id
  | e::l => recorre D l ∘ vuelta D e

theorem gana (h : x≡y [MOD 3^k]) (v : k+1≤n) (e : ℕ) :
    vuelta (3^n) e x≡vuelta (3^n) e y [MOD 3^(k+1)] := by
  have a : 4^e*(3*x+1)≡4^e*(3*y+1) [MOD 3^(k+1)] := by
    rw [pow_succ']
    exact ((h.mul_left' 3).add_right 1).mul_left _
  have d := pow_dvd_pow 3 v
  exact ((Nat.mod_modEq _ _).of_dvd d).trans (a.trans ((Nat.mod_modEq _ _).of_dvd d).symm)

theorem acerca (h : x≡y [MOD 3^k]) (v : k+l.length≤n) :
    recorre (3^n) l x≡recorre (3^n) l y [MOD 3^(k+l.length)] := by
  induction l generalizing k x y with
  | nil => exact h
  | cons e l ih =>
    simp only [List.length_cons] at v ⊢
    rw [show k+(l.length+1)=k+1+l.length by omega]
    exact ih (gana h (by omega : k+1≤n) e) (by omega)

theorem queda_dentro (d : 3∣D) (p : x∈unos D) (l : List ℕ) :
    recorre D l x∈unos D := by
  induction l generalizing x with
  | nil => exact p
  | cons e l ih => exact ih (queda e d p)

theorem reune (c : l.length=w) (p : x∈unos (3^(w+1))) (r : y∈unos (3^(w+1))) :
    recorre (3^(w+1)) l x=recorre (3^(w+1)) l y := by
  have d : 3∣3^(w+1) := dvd_pow_self _ (by omega : w+1≠0)
  have a : x≡y [MOD 3^1] := (uno.mp p).2.trans (uno.mp r).2.symm
  have b := acerca a (by omega : 1+l.length≤w+1)
  rw [show 1+l.length=w+1 by omega] at b
  exact b.eq_of_lt_of_lt (uno.mp (queda_dentro d p l)).1 (uno.mp (queda_dentro d r l)).1

theorem palabra (u : Respeta f) (v : n≤w) :
    ∃ l : List ℕ, l.length=n ∧ (∀ e∈l, e<3) ∧
      coste (3^(w+1)) f (recorre (3^(w+1)) l)≤13*n*(ajenos (3^(w+1)) f).card := by
  induction n with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    simp [coste,dif,recorre]
  | succ n ih =>
    obtain ⟨l,t,p,c⟩ := ih (by omega)
    obtain ⟨e,s,a⟩ := elige u (by omega : 0<w) (recorre (3^(w+1)) l)
    refine ⟨e::l,by simp [t],?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro s p
    rw [recorre]
    exact a.trans ((Nat.add_le_add_left c _).trans_eq (by ring))

end CodexBAvocetasUnaPalabraQueReuneLosRestos
#print axioms CodexBAvocetasUnaPalabraQueReuneLosRestos.gana
#print axioms CodexBAvocetasUnaPalabraQueReuneLosRestos.acerca
#print axioms CodexBAvocetasUnaPalabraQueReuneLosRestos.queda_dentro
#print axioms CodexBAvocetasUnaPalabraQueReuneLosRestos.reune
#print axioms CodexBAvocetasUnaPalabraQueReuneLosRestos.palabra
