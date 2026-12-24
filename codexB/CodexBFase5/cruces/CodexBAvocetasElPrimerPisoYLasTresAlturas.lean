import CodexBAvocetasDosAlturasSostienenLaAnterior

/- Codex B · R908 · Avocetas. Para cada desigualdad entre x y D+x en la primera ventana, la lista local detecta una columna impar en una de tres alturas con a lo sumo cuatro pasos. -/
namespace CodexBAvocetasElPrimerPisoYLasTresAlturas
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

open CodexBAvocetasUnaVueltaEnLosRestosUno (unos ajenos uno ajeno impar_D)
open CodexBAvocetasLaRespuestaMinoritaria (otros minoria abarca)
open CodexBAvocetasSeguirUnaExcepcionConcreta (Falla)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel lee_nivel paridad)
variable {q : ℕ}

open CodexBAvocetasLosAntecedentesDeUnConjunto (proyectados cota existe)

open CodexBAvocetasLasColumnasQueNingunRelojReune (impares faltan falla testigo excluye copia tres_pisos)
open CodexBAvocetasLaReglaExactaDeUnaColumna (sitio orden valor)
open CodexBAvocetasSeguirUnaExcepcionConcreta (siguiente)
open CodexBAvocetasCuatroListasParaTresNiveles (Orden Cabe fila salto)
open CodexBAvocetasDeLasListasALosDosExtremos (Anula extremos_de_cuatro)
open CodexBAvocetasLevantarUnaColumnaMixta (posiciones)
open CodexBAvocetasDeTresNivelesAUnSalto (digito)
open CodexBAvocetasBorrarLasParejasDeIndices (lee)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open Reinicios (peso)
variable {t : Orden}

open CodexBAvocetasDosAlturasSostienenLaAnterior (dos_niveles tres_niveles cota_uno cota_tres)

def corta (D : ℕ) (f : Fila) := (ajenos D f).filter fun x=>x<D

theorem dentro (p : 0<w) (u : z%3≠0) (a : z<3^w)
    (l : Cabe (3^w) z t) (h : valor f w z t=true) :
    sitio w z t∈tres_niveles w f := by
  obtain ⟨k,v,i⟩ := t
  obtain ⟨_,o,r⟩ := l
  change i<2^k*3^v at o
  change v+peso k (3^w*i+z)≤2 at r
  have b : (3^w*i+z)%3≠0 := by
    have : 3∣3^w*i := dvd_mul_of_dvd_left (dvd_pow_self _ p.ne') _
    omega
  have c : 3^w*i+z<2^k*3^(v+w) := by
    apply lt_of_lt_of_le (show 3^w*i+z<3^w*(i+1) by rw [Nat.mul_succ];omega)
    exact (Nat.mul_le_mul_left _ o).trans_eq (by ring)
  have j := interior (x:=3^w*i+z) (y:=2^k*3^(v+w)-(3^w*i+z)) (b:=3^(v+w)) (d:=k)
    (Nat.add_sub_of_le c.le) (by omega)
  rw [←pow_add] at j
  let n := peso k (3^w*i+z)+(v+w)
  have e : sitio w z (k,v,i)∈impares n f := falla.mpr ⟨j,sigue b k,h⟩
  rcases (show n=w ∨ n=w+1 ∨ n=w+2 by unfold n;omega) with q|q|q
  · rw [q] at e
    exact mem_union_left _ e
  · rw [q] at e
    exact mem_union_right _ (mem_union_left _ e)
  rw [q] at e
  exact mem_union_right _ (mem_union_right _ e)

theorem localiza (u : Respeta f) (p : 0<w) (b : z%3≠0) (a : z<3^w)
    (l : z∉proyectados (3^w) 4 (tres_niveles w f)) :
    Anula (3^w) z (posiciones f (3^w) z) := by
  intro t s
  have h := orden u w z t
  rw [h]
  apply Bool.eq_false_iff.mpr
  intro v
  exact l (existe (j:=t.1) (n:=t.2.2) s.1 (dentro p b a s v) a)

theorem primera (u : Respeta f) (p : 0<w) (a : x∈corta (3^w) f) :
    4*x%3^w∈proyectados (3^w) 4 (tres_niveles w f) := by
  obtain ⟨v,c⟩ := mem_filter.mp a
  obtain ⟨_,b,t⟩ := ajeno.mp v
  have o := impar_D w
  obtain ⟨j,s,z,r,q,e,g⟩ := digito c (dvd_pow_self _ p.ne') b o
  rw [←g,Nat.mul_add_mod,Nat.mod_eq_of_lt r]
  by_contra n
  apply t
  have h := extremos_de_cuatro (localiza u p q r n) o s e
  unfold posiciones at h
  rw [g,show 3^w*(4+j)+z=4*(3^w+x) by rw [mul_add,add_assoc,g];ring] at h
  rw [←doble u 2 x,←doble u 2 (3^w+x)]
  exact h

theorem total (u : Respeta f) (p : 0<w) :
    (corta (3^w) f).card≤1984*(dos_niveles w f).card := by
  have a := copia (w:=w) (S:=corta (3^w) f) 2 (fun _ t=>(mem_filter.mp t).2)
    (A:=proyectados (3^w) 4 (tres_niveles w f)) (fun _ t=>primera u p t)
  have c := cota (3^w) 4 (tres_niveles w f)
  have l := cota_tres u p
  omega

end CodexBAvocetasElPrimerPisoYLasTresAlturas
#print axioms CodexBAvocetasElPrimerPisoYLasTresAlturas.dentro
#print axioms CodexBAvocetasElPrimerPisoYLasTresAlturas.localiza
#print axioms CodexBAvocetasElPrimerPisoYLasTresAlturas.primera
#print axioms CodexBAvocetasElPrimerPisoYLasTresAlturas.total
