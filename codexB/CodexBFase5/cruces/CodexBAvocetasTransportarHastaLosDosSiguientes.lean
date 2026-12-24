import CodexBAvocetasCincoBitsBastanParaTodaPotencia

/- Codex B · R879 · Avocetas. La proyección de una orden admisible termina en una columna de 3D o de 9D. Al sumar la lista desaparecen todos los índices salvo los cuatro que interesan. -/
namespace CodexBAvocetasTransportarHastaLosDosSiguientes
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasBorrarLasParejasDeIndices (reduce conserva)
variable {r m N : ℕ}

open CodexBAvocetasVeinticuatroListasHaciaAtras (banco resultado)

open CodexBAvocetasLaEleccionDeCincoBits (Admitida Sirve finita potencia)
open CodexBAvocetasDecidirLaListaPorCuatroBits (resto)

open CodexBAvocetasCincoBitsBastanParaTodaPotencia (elige)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro Tres posiciones cambio lleva)
open CodexBAvocetasHastaElDobleDelNivel (Fase Piso menor)
open CodexBAvocetasTresNivelesYTodoElIntervalo (intervalo todos)

def Dos (w : ℕ) (f : Fila) := Fase (3^(w+1)) f ∧ Fase (3^(w+2)) f

theorem proyecta (u : Respeta f) (h : Dos w f) (o : 1≤v+peso k x)
    (l : v+peso k x≤2) (p : x%3≠0) (c : x<2^k*3^(v+w)) :
    cuatro f (2^k*3^(v+w)) x=false := by
  have b := interior (x:=x) (y:=2^k*3^(v+w)-x) (b:=3^(v+w)) (d:=k)
    (Nat.add_sub_of_le c.le) (by omega)
  rw [←pow_add] at b
  rw [lleva u (show Trazo k (peso k x) x (iterar k x) from ⟨rfl,rfl⟩),←pow_add]
  rcases (show peso k x+(v+w)=w+1 ∨ peso k x+(v+w)=w+2 by omega) with a|a
  · rw [a] at b ⊢
    exact h.1 _ (sigue p k) b
  rw [a] at b ⊢
  exact h.2 _ (sigue p k) b

theorem una (u : Respeta f) (h : Dos w f) (b : 0<w) (p : z%3≠0) (c : z<3^w) :
    ∀ t : Orden, Admitida (3^w) z t →
      lee (posiciones f (3^w) z) (fila t.2.2 (salto t))=false := by
  rintro ⟨k,v,i⟩ ⟨_,l,o,g⟩
  change i<2^k*3^v at l
  have a : (3^w*i+z)%3≠0 := by
    have : 3∣3^w*i := dvd_mul_of_dvd_left (dvd_pow_self _ b.ne') _
    omega
  have t : 3^w*i+z<2^k*3^(v+w) := by
    apply lt_of_lt_of_le (show 3^w*i+z<3^w*(i+1) by rw [Nat.mul_succ];omega)
    exact (Nat.mul_le_mul_left _ l).trans_eq (by ring)
  rw [cambio,salto]
  dsimp only
  rw [mul_assoc,←pow_add]
  exact proyecta u h o g a t

theorem varias (u : Respeta f) (h : Dos w f) (b : 0<w) (p : z%3≠0) (c : z<3^w)
    (s : Sirve (3^w) z l) : lee (posiciones f (3^w) z) (claves l)=false := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [claves,List.flatMap_cons,junta,una u h b p c _ (s t (by simp)),Bool.false_xor]
    exact ih (fun q a=>s _ (by simp [a]))

end CodexBAvocetasTransportarHastaLosDosSiguientes
#print axioms CodexBAvocetasTransportarHastaLosDosSiguientes.proyecta
#print axioms CodexBAvocetasTransportarHastaLosDosSiguientes.una
#print axioms CodexBAvocetasTransportarHastaLosDosSiguientes.varias
