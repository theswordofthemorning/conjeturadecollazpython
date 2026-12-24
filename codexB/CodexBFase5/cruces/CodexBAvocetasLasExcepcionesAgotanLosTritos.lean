import CodexBAvocetasUnaExcepcionConOtroTrito

/- Codex B · R874 · Avocetas. Al repetirse la excepción dentro de la ventana, cada vuelta gana un trito de coincidencia con 1. Al alcanzar w tritos ya no existe tal impar. -/
namespace CodexBAvocetasLasExcepcionesAgotanLosTritos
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

open CodexBAvocetasDeTresNivelesAUnSalto (Salto recupera)
open CodexBAvocetasCuatroPorImpar (unidad)

open CodexBAvocetasElGiroRecuperaCadaUnidad (todas)

open CodexBAvocetasHastaElDobleDelNivel (Piso Fase menor par mitad doble_piso despliega)
variable {r n : ℕ}

open CodexBAvocetasLaParejaDeLasDosRamasAltas (pareja cuatro_pisos)

open CodexBAvocetasUnaExcepcionConOtroTrito (Excepcion Inicial arriba sube impar)

theorem gana (p : 3^(k+1)∣D) (a : x≡1 [MOD 3^k])
    (b : 4*y=3*x+1 ∨ 4*y=3*x+1+2*D) : y≡1 [MOD 3^(k+1)] := by
  have h : 3*x+1≡4*1 [MOD 3^(k+1)] := by
    rw [pow_succ']
    exact (a.mul_left' 3).add_right 1
  have c : Nat.Coprime (3^(k+1)) 4 := (show Nat.Coprime 3 4 by decide).pow_left _
  apply Nat.ModEq.cancel_left_of_coprime c.gcd_eq_one
  rcases b with r|r
  · rwa [r]
  have z : 2*D≡0 [MOD 3^(k+1)] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right p 2)
  rw [r]
  exact (h.add z)

theorem repite (u : Respeta f) (h : Fase (3^w) f) (l : Inicial (3^w) f)
    (c : 0<w) (b : Excepcion (3^w) f x) (v : k≤w) :
    ∃ y, Excepcion (3^w) f y ∧ y≡1 [MOD 3^k] := by
  induction k with
  | zero => exact ⟨x,b,by simp [Nat.ModEq];omega⟩
  | succ k ih =>
    obtain ⟨z,e,p⟩ := ih (by omega)
    have o := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=w))
    obtain ⟨y,t,r⟩ := sube u h l (dvd_pow_self _ c.ne') o e
    exact ⟨y,t,gana (pow_dvd_pow _ v) p r⟩

theorem imposible (u : Respeta f) (l : Inicial D f) (o : D%2=1)
    (b : Excepcion D f x) (e : x≡1 [MOD D]) : False := by
  obtain ⟨p,z⟩ := arriba u l b
  have c := b.2.1
  have h : 1<D := by omega
  have a : D≤x := by omega
  rw [Nat.ModEq,Nat.mod_eq_sub_mod a,Nat.mod_eq_of_lt (by omega : x-D<D),
    Nat.mod_eq_of_lt h] at e
  omega

theorem propaga (u : Respeta f) (h : Fase (3^w) f) (l : Inicial (3^w) f)
    (c : 0<w) : Piso (4*3^w) f := by
  have o := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=w))
  apply cuatro_pisos u h _ (dvd_pow_self _ c.ne') o
  intro x p t
  by_contra r
  obtain ⟨_,b,e⟩ := repite u h l c (x:=x) ⟨p,t,r⟩ le_rfl
  exact imposible u l o b e

end CodexBAvocetasLasExcepcionesAgotanLosTritos
#print axioms CodexBAvocetasLasExcepcionesAgotanLosTritos.gana
#print axioms CodexBAvocetasLasExcepcionesAgotanLosTritos.repite
#print axioms CodexBAvocetasLasExcepcionesAgotanLosTritos.imposible
#print axioms CodexBAvocetasLasExcepcionesAgotanLosTritos.propaga
