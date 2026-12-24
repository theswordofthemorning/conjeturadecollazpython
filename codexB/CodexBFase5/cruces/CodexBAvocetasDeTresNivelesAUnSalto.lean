import CodexBAvocetasLevantarUnaColumnaMixta

/- Codex B · R869 · Avocetas. Para D igual a una potencia positiva de tres, las cuatro listas recuperan la igualdad f(x)=f(x+D) en toda unidad menor que D. Se toma el cociente de 4x entre D. -/
namespace CodexBAvocetasDeTresNivelesAUnSalto
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasDecidirLaListaPorCuatroBits (elige)

open CodexBAvocetasDeLasListasALosDosExtremos (Anula extremos_de_cuatro)
open CodexBAvocetasColumnas (Respeta Invariantes columnas)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)

open CodexBAvocetasLevantarUnaColumnaMixta (cuatro Tres posiciones mezcla)
open CodexBAvocetasReducirTodoElPeriodo (doble)

def Salto (D : ℕ) (f : Fila) := ∀ x, x%3≠0 → x<D → f x=f (D+x)

theorem digito (c : x<D) (e : 3∣D) (p : x%3≠0) (o : D%2=1) :
    ∃ j<4, ∃ z<D, z%3≠0 ∧ z%2=j%2 ∧ D*j+z=4*x := by
  let j := 4*x/D
  let z := 4*x%D
  have b : j<4 := (Nat.div_lt_iff_lt_mul (by omega : 0<D)).mpr (by omega)
  have l : D*j+z=4*x := Nat.div_add_mod _ _
  have a : 3∣D*j := dvd_mul_of_dvd_left e _
  have u : (D*j)%2=j%2 := by rw [Nat.mul_mod,o,one_mul,Nat.mod_mod]
  exact ⟨j,b,z,Nat.mod_lt _ (by omega),by omega,by omega,l⟩

theorem recupera (u : Respeta f) (h : Tres w f) (b : 0<w) : Salto (3^w) f := by
  intro x p c
  have o := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=w))
  obtain ⟨j,t,z,v,q,e,r⟩ := digito c (dvd_pow_self _ b.ne') p o
  have a := extremos_de_cuatro (mezcla u h b q v) o t e
  unfold posiciones at a
  rw [r,show 3^w*(4+j)+z=4*(3^w+x) by rw [mul_add,add_assoc,r];ring] at a
  rw [←doble u 2 x,←doble u 2 (3^w+x)]
  exact a

end CodexBAvocetasDeTresNivelesAUnSalto
#print axioms CodexBAvocetasDeTresNivelesAUnSalto.digito
#print axioms CodexBAvocetasDeTresNivelesAUnSalto.recupera
