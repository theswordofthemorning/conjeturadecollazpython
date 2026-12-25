import CodexBAvocetasDosReglasFaltanTambienALosDieciseis

/- Codex B · R2141 · Avocetas. El intervalo de la primera visita
da un verificador de ausencias. Para cada par de peso y longitud
se prueban como máximo un entero más que el tercio del peso. -/
namespace CodexBAvocetasElIntervaloPasaAlNucleo
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita)
open CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina (siempre)
open CodexBAvocetasElSumandoDeLaColumna (identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (origen)

def alguno (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) || alguno f n

def camino (x Z : ℕ) : ℕ → ℕ → Bool
  | 0,y => decide (y=Z)
  | k+1,y => decide (x≤T y) && camino x Z k (T y)

def franja (x Z k p : ℕ) : Bool :=
  let A := 2^k*Z
  let B := 3^p
  decide (B*(2*x-1)≤3*A) && decide (3*A≤B*(3*(x-1)+p)) &&
  alguno (fun j=>decide (A/B-j<x) && camino x Z k (A/B-j)) (p/3)

def hay (x Z H : ℕ) := alguno (fun k=>alguno (franja x Z k) k) H

variable {x y Z k p j m H D : ℕ}

theorem visto {f : ℕ → Bool} (a : j≤m) (v : f j=true) :
    alguno f m=true := by
  induction m with
  | zero =>
    rw [show j=0 by omega] at v
    exact v
  | succ m ih =>
    rw [alguno,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le a with rfl|h
    · exact Or.inl v
    exact Or.inr (ih (by omega))

theorem avanza (e : iterar k y=Z) (a : ∀i≤k,0 < i → x ≤ iterar i y) :
    camino x Z k y=true := by
  induction k generalizing y with
  | zero => exact decide_eq_true e
  | succ k ih =>
    rw [camino,Bool.and_eq_true]
    have b (j : ℕ) : iterar j (T y)=iterar (j+1) y := by
      rw [Nat.add_comm j, sumar]
      rfl
    refine ⟨decide_eq_true (a 1 (by omega) (by decide)),ih ((b k).trans e) ?_⟩
    intro i l _
    rw [b]
    exact a _ (by omega) (by omega)

theorem intervalo {A B : ℕ} (b : 0<B) (u : B*y≤A)
    (v : 3*A≤B*(3*y+p)) : ∃j≤p/3,A/B-j=y := by
  have s : y≤A/B := (Nat.le_div_iff_mul_le b).mpr (by rwa [mul_comm])
  have f : B*(3*(A/B))≤B*(3*y+p) := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 3 (Nat.mul_div_le A B)).trans v
  have g := Nat.le_of_mul_le_mul_left f b
  exact ⟨A/B-y,by omega,by omega⟩

theorem banda (l : k≤H) (b : borde H<x) (q : y<x)
    (a : ∀i≤k,0 < i → x ≤ iterar i y) (r : 2*x≤3*y+1)
    (e : iterar k y=Z) : franja x Z k (peso k y)=true := by
  have c := siempre b l q.le (fun i f=>a i f.le)
  have u : 3^peso k y*y≤2^k*Z := by rw [←e,identidad];exact Nat.le_add_right ..
  have v := origen c
  rw [e] at v
  obtain ⟨j,t,z⟩ := intervalo (by positivity) u v
  unfold franja
  dsimp only
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ?_,decide_eq_true ?_⟩,visto t ?_⟩
  · calc
      _ ≤ 3^peso k y*(3*y) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*(3^peso k y*y) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ u
  · exact v.trans (Nat.mul_le_mul_left _ (by omega))
  · rw [z,Bool.and_eq_true]
    exact ⟨decide_eq_true q,avanza e a⟩

theorem libre (b : borde H<x) (a : x ≤ iterar D x)
    (h : hay x (iterar D x) H=false) : Libre x D H := by
  classical
  intro i l z
  have u : ∃k,Cita x D k := ⟨i,z⟩
  have m := (Nat.find_min' u z).trans l
  obtain ⟨y,q,e⟩ := Nat.find_spec u
  have f (j : ℕ) (t : j≤Nat.find u) (g : 0<j) : x ≤ iterar j y := by
    by_contra! w
    exact Nat.find_min u (show Nat.find u-j<Nat.find u by omega)
      ⟨_,w,by rw [←sumar,Nat.add_sub_of_le t,e]⟩
  have p : 1≤Nat.find u := by
    by_contra! s
    rw [show Nat.find u=0 by omega] at e
    change y=iterar D x at e
    omega
  have r : 2*x≤3*y+1 := by
    have g := f 1 p (by decide)
    change x≤T y at g
    unfold T at g
    split at g <;> omega
  exact Bool.false_ne_true (h.symm.trans (visto m (visto (pocos ..) (banda m b q f r e))))

end CodexBAvocetasElIntervaloPasaAlNucleo
#print axioms CodexBAvocetasElIntervaloPasaAlNucleo.visto
#print axioms CodexBAvocetasElIntervaloPasaAlNucleo.avanza
#print axioms CodexBAvocetasElIntervaloPasaAlNucleo.intervalo
#print axioms CodexBAvocetasElIntervaloPasaAlNucleo.banda
#print axioms CodexBAvocetasElIntervaloPasaAlNucleo.libre
