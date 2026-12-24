import CodexBDosRamasQueSubenJuntas

/- Codex B · R320. Dos ramas, una racha de longitud prescrita y un encuentro a un paso de desfase. -/
namespace CodexBEncuentroTrasElAscenso
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBDosRamasQueSubenJuntas (ala natural tipo inicial primer_paso tramo cifra_d disjuntas)
open CodexBNingunMargenConstante (eleva)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta avanza)
open Salidas (T iterar sumar)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y p a b c n i j k r L P w t : ℕ} {d e : ℤ}
set_option maxHeartbeats 2600000

theorem doble (h : x%9=8) (a : x%4=2) :
    cifra x=2 ∧ U x%9=2 ∧ 4*U x=3*x+2 := by
  have g : Sitio x := .inr h
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen g⟩)
  rw [cifra,(concreta f k).2.1,(avanza f k).1]
  cases f <;> simp [tabla,inicio,fin,pos] at h a ⊢ <;> omega

theorem cuatro (h : x%9=8) (a : 4∣x) : U x=x/4 := by
  have g : Sitio x := .inr h
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen g⟩)
  rw [(avanza f k).1]
  cases f <;> simp [tabla,inicio,fin] at h a ⊢ <;> omega

theorem extremos (h : 261*3^p=15+2^(n+3)*t) :
    ∃ u v, U^[p+1] (ala p)=u ∧ U^[p+1] (ala (p+1))=v ∧
    cifra (U^[p] (ala p))=2 ∧ u%9=2 ∧ v%9=8 ∧ v=4*u ∧ U v=u ∧
    2^n∣D u ∧ 2^n∣D v := by
  obtain ⟨_,a,b⟩ := tramo p (le_refl p)
  obtain ⟨_,c,f⟩ := tramo (p+1) (by omega : p≤p+1)
  rw [Nat.sub_self,pow_zero,mul_one] at b
  rw [show p+1-p=1 by omega,pow_one] at f
  rw [pow_add,mul_assoc] at h
  have g : 261*3^p=15+8*(2^n*t) := by rw [h]; ring
  obtain ⟨l,d,e⟩ := doble a (by omega)
  obtain ⟨_,_,s,z⟩ := primer_paso c (by omega)
  have q : U (U^[p] (ala (p+1)))=4*U (U^[p] (ala p)) := by omega
  have m := cuatro s (by rw [q];exact dvd_mul_right _ _)
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  refine ⟨_,_,rfl,rfl,l,d,s,q,by omega,?_⟩
  have d₁ := (tamano (.inl d)).2.2
  have d₂ := (tamano (.inr s)).2.2
  have w : 3*D (U (U^[p] (ala p)))=2^n*(2*t) := by rw [mul_left_comm];omega
  have hh : 2^n∣D (U (U^[p] (ala p))) :=
    ((by decide : Nat.Coprime 2 3).pow_left n).dvd_of_dvd_mul_left ⟨_,w⟩
  exact ⟨hh,by rw [show D (U (U^[p] (ala (p+1))))=4*D (U (U^[p] (ala p))) by omega]
               exact dvd_mul_of_dvd_right hh _⟩

theorem pareja (r B : ℕ) :
    ∃ p≥B, Igual (ala p) (ala (p+1)) (p+1+r) ∧
      U^[p+1] (ala p)=U^[p+2] (ala (p+1)) := by
  obtain ⟨p,l,t,h⟩ := eleva ((5*r+1)/2) B
  obtain ⟨u,v,e,f,a,b,c,_,g,d,w⟩ := extremos h
  refine ⟨p,l,?_,by rw [Function.iterate_succ_apply' U (p+1),f,g,e]⟩
  intro i j
  by_cases s : i<p
  · rw [cifra_d s,cifra_d (by omega : i<p+1)]
  by_cases m : i=p
  · rw [m,a,cifra_d (by omega : p<p+1)]
  have t₀ : Racha u r := (cadena (.inl b)).mpr (by unfold costo;rw [b,ite_eq_left rfl];exact d)
  have t₁ : Racha v r := (cadena (.inr c)).mpr (dvd_trans
    (pow_dvd_pow _ (by unfold costo;split <;> omega)) w)
  obtain ⟨j',rfl⟩ := Nat.exists_eq_add_of_le (by omega : p+1 ≤ i)
  rw [add_comm (p+1),Function.iterate_add_apply,e,Function.iterate_add_apply U j' (p+1),f,
    t₀ j' (by omega),t₁ j' (by omega)]

end CodexBEncuentroTrasElAscenso
#print axioms CodexBEncuentroTrasElAscenso.doble
#print axioms CodexBEncuentroTrasElAscenso.cuatro
#print axioms CodexBEncuentroTrasElAscenso.extremos
#print axioms CodexBEncuentroTrasElAscenso.pareja
