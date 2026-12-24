import CodexBNingunMargenConstante

/- Codex B · R319. La pareja 9·2^p−1 y 9·2^(p+1)−1.
   Sus ascensos están separados y emiten sólo la cifra 2. -/
namespace CodexBDosRamasQueSubenJuntas
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta avanza)
open Salidas (T iterar)
open CodexBPalabrasDeCincoLetras (pasos)
open CodexBRetornoDeLetras (datos)
open CodexBInduccionEnCincoLetras (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y p a b n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 2200000

def ala (p : ℕ) := 9*2^p-1

theorem natural (p : ℕ) : ala p+1=9*2^p := Nat.sub_add_cancel (by have := Nat.two_pow_pos p;omega)

theorem tipo (p : ℕ) : ala p%9=8 := by have := natural p;omega

theorem inicial (p : ℕ) : Sitio (ala p) := .inr (tipo p)

theorem primer_paso (h : x%9=8) (u : x%2=1) :
    cifra x=2 ∧ U x=T x ∧ U x%9=8 ∧ 2*(U x+1)=3*(x+1) := by
  have b : Sitio x := .inr h
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen b⟩)
  rw [cifra,(concreta f k).2.1,(avanza f k).1,T,u]
  cases f <;> simp [tabla,inicio,fin,pos] at h u ⊢ <;> omega

theorem asciende (a : x%9=8) (u : 2^p∣x+1) (h : i≤p) :
    U^[i] x = iterar i x ∧ U^[i] x%9=8 ∧ 2^i*(U^[i] x+1)=3^i*(x+1) := by
  induction i generalizing p x with
  | zero => exact ⟨by rw [iterar];rfl,a,by simp⟩
  | succ i ih =>
    have b : x%2=1 := by
      have r : 2∣x+1 := dvd_trans (by simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1≤p)) u
      omega
    obtain ⟨_,l,r,s⟩ := primer_paso a b
    have c : 2^i∣U x+1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      rw [←pow_succ',s]
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ h) u) _
    obtain ⟨v,g,t⟩ := ih r c le_rfl
    rw [Function.iterate_succ_apply,iterar,←l]
    refine ⟨v,g,?_⟩
    rw [pow_succ',mul_assoc,t,mul_left_comm,s,pow_succ,mul_assoc]

theorem tramo (p : ℕ) (h : i≤p) :
    U^[i] (ala p) = iterar i (ala p) ∧ U^[i] (ala p)%9=8 ∧
    U^[i] (ala p)+1=9*3^i*2^(p-i) := by
  have g : 2^p∣ala p+1 := by rw [natural];exact dvd_mul_left _ _
  obtain ⟨e,b,u⟩ := asciende (tipo p) g h
  refine ⟨e,b,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i)
  rw [u,natural,mul_left_comm (2^i),←pow_add,Nat.add_sub_of_le h]
  ring

theorem cifra_d (h : i<p) : cifra (U^[i] (ala p))=2 := by
  obtain ⟨_,a,b⟩ := tramo p h.le
  have d : 2∣9*3^i*2^(p-i) := dvd_mul_of_dvd_right
    (by simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1≤p-i)) _
  exact (primer_paso a (by omega)).1

theorem disjuntas (a : i≤p) (b : j≤p+1) : U^[i] (ala p)≠U^[j] (ala (p+1)) := by
  intro h
  have s := (tramo p a).2.2
  have t := (tramo (p+1) b).2.2
  rw [h,t] at s
  have g {u v : ℕ} (f : 9*3^u*2^v=9*3^i*2^(p-i)) : u ≤ i := by
    have q : 3^u∣3^i*2^(p-i) := by
      have e := Nat.eq_of_mul_eq_mul_left (by decide : 0<9)
        (show 9*(3^u*2^v)=9*(3^i*2^(p-i)) by simpa only [mul_assoc] using f)
      rw [←e];exact dvd_mul_right _ _
    exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_dvd
      (by positivity) (((by decide : Nat.Coprime 3 2).pow u (p-i)).dvd_of_dvd_mul_right q))
  have r := g s
  have q : 2^(p+1-j)∣9*3^i*2^(p-i) := by rw [←s];exact dvd_mul_left _ _
  have d : Nat.Coprime (2^(p+1-j)) (9*3^i) :=
    (Nat.Coprime.mul_right (by decide : Nat.Coprime 2 9)
      ((by decide : Nat.Coprime 2 3).pow_right i)).pow_left _
  have e := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_dvd (by positivity) (d.dvd_of_dvd_mul_left q))
  omega

end CodexBDosRamasQueSubenJuntas
#print axioms CodexBDosRamasQueSubenJuntas.natural
#print axioms CodexBDosRamasQueSubenJuntas.tipo
#print axioms CodexBDosRamasQueSubenJuntas.inicial
#print axioms CodexBDosRamasQueSubenJuntas.primer_paso
#print axioms CodexBDosRamasQueSubenJuntas.asciende
#print axioms CodexBDosRamasQueSubenJuntas.tramo
#print axioms CodexBDosRamasQueSubenJuntas.cifra_d
#print axioms CodexBDosRamasQueSubenJuntas.disjuntas
