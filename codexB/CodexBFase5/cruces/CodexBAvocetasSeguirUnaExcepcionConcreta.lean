import CodexBAvocetasLaReglaExactaDeUnaColumna

/- Codex B · R882 · Avocetas. Una columna de paridad impar produce otra de la misma paridad en uno o dos niveles. La siguiente posición se calcula con una orden de la lista correspondiente a la columna inicial. -/
namespace CodexBAvocetasSeguirUnaExcepcionConcreta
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

open CodexBAvocetasTransportarHastaLosDosSiguientes (Dos varias)
open CodexBAvocetasCuatroPorImpar (ceros)

open CodexBAvocetasDosNivelesRecuperanElAnterior (ocho)
variable {t : Orden}

open CodexBAvocetasLaReglaExactaDeUnaColumna (nivel sitio valor suma identidad activa)

abbrev Columna := ℕ × ℕ

def Falla (f : Fila) (a : Columna) :=
  0<a.1 ∧ a.2%3≠0 ∧ a.2<3^a.1 ∧ cuatro f (3^a.1) a.2=true

def Sigue (a b : Columna) (r : ℕ) (t : Orden) :=
  r<8 ∧ ∃ z<3^a.1, 3^a.1*r+z=8*a.2 ∧
    (∃ l∈banco r, Sirve (3^a.1) z l ∧ t∈l) ∧
    b=(nivel a.1 z t,sitio a.1 z t)

theorem valida (h : Admitida (3^w) z t) (b : 0<w) (p : z%3≠0) (c : z<3^w) :
    w+1≤nivel w z t ∧ nivel w z t≤w+2 ∧
    sitio w z t%3≠0 ∧ sitio w z t<3^nivel w z t := by
  obtain ⟨k,v,i⟩ := t
  obtain ⟨_,l,o,g⟩ := h
  change i<2^k*3^v at l
  have a : (3^w*i+z)%3≠0 := by
    have : 3∣3^w*i := dvd_mul_of_dvd_left (dvd_pow_self _ b.ne') _
    omega
  have e : 3^w*i+z<2^k*3^(v+w) := by
    apply lt_of_lt_of_le (show 3^w*i+z<3^w*(i+1) by rw [Nat.mul_succ];omega)
    exact (Nat.mul_le_mul_left _ l).trans_eq (by ring)
  have j := interior (x:=3^w*i+z) (y:=2^k*3^(v+w)-(3^w*i+z)) (b:=3^(v+w)) (d:=k)
    (Nat.add_sub_of_le e.le) (by omega)
  rw [←pow_add] at j
  dsimp only [sitio,nivel] at *
  exact ⟨by omega,by omega,sigue a k,j⟩

theorem siguiente {a : Columna} (u : Respeta f) (h : Falla f a) :
    ∃ b : Columna, Falla f b ∧ a.1+1≤b.1 ∧ b.1≤a.1+2 ∧ ∃ r t, Sigue a b r t := by
  obtain ⟨w,x⟩ := a
  change 0<w ∧ x%3≠0 ∧ x<3^w ∧ cuatro f (3^w) x=true at h
  obtain ⟨c,p,b,h⟩ := h
  let r := 8*x/3^w
  let z := 8*x%3^w
  have a : r<8 := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^w)).mpr (by omega)
  have e : 3^w*r+z=8*x := Nat.div_add_mod _ _
  have q : z<3^w := Nat.mod_lt _ (by positivity)
  have v : z%3≠0 := by
    have : 3∣3^w*r := dvd_mul_of_dvd_left (dvd_pow_self _ c.ne') _
    omega
  obtain ⟨l,i,s⟩ := elige a e
  rw [identidad u a e i] at h
  obtain ⟨t,j,o⟩ := activa h
  obtain ⟨g,k,l',z'⟩ := valida (s t j) c v q
  exact ⟨(nivel w z t,sitio w z t),⟨show 0<nivel w z t by omega,l',z',o⟩,
    g,k,r,t,a,z,q,e,⟨l,i,s,j⟩,rfl⟩

end CodexBAvocetasSeguirUnaExcepcionConcreta
#print axioms CodexBAvocetasSeguirUnaExcepcionConcreta.valida
#print axioms CodexBAvocetasSeguirUnaExcepcionConcreta.siguiente
