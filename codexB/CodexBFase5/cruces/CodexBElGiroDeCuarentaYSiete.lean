import CodexBElPasoALaRacha

/- Codex B · R324. Se prepara el ascenso de las ramas 47 y 7 para que empiecen a la vez dos rachas largas. -/
namespace CodexBElGiroDeCuarentaYSiete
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
open CodexBOchoFilas (origen concreta)
open Salidas (T iterar sumar)
open CodexBEncuentroTrasElAscenso (pareja)
open CodexBTriangulacionDeTodasLasRamas (Ve Alcanza)
open CodexBMismoViajeEnCincoLetras (visita identidad)
open CodexBPalabrasDeCincoLetras (avanza)
open IgualdadIdentitaria (Identicos)
open CodexBRelojDeLosTres (recorta)
open CodexBEncuentroTrasElAscenso (doble cuatro)
open CodexBDosRamasQueSubenJuntas (asciende)
open CodexBNingunMargenConstante (nueve impar)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y p a b c n i j k r L P w t : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

theorem eleva_menos (n B : ℕ) : ∃ p≥B, ∃ t : ℕ, 261*3^p+1=2^(n+3)*t := by
  induction n with
  | zero =>
    obtain ⟨a,h⟩ := nueve B
    refine ⟨2^(B+1)+1,?_,98+261*3*2^B*(1+2*a),?_⟩
    · have := Nat.lt_two_pow_self (n:=B+1)
      omega
    rw [pow_succ 3,h,pow_add];ring
  | succ n ih =>
    obtain ⟨p,l,t,h⟩ := ih
    rcases Nat.even_or_odd t with ⟨u,rfl⟩|⟨u,rfl⟩
    · refine ⟨p,l,u,?_⟩
      rw [show n+1+3=n+3+1 by omega,pow_succ,h];ring
    obtain ⟨a,g⟩ := nueve n
    obtain ⟨b,w⟩ := impar p
    refine ⟨p+2^(n+1),l.trans (Nat.le_add_right ..),u+1+a+b+2*a*b,?_⟩
    rw [pow_add 3 p,g,←mul_assoc,mul_add,mul_one,
      show n+1+3=n+3+1 by omega,pow_succ 2 (n+3),
      add_right_comm,h,w]
    ring

def rama (a p : ℕ) := 9*a*2^p-1

theorem sube (u : 0<a) (p : ℕ) :
    (rama a p)%9=8 ∧
    (∀ i<p, cifra (U^[i] (rama a p))=2) ∧ U^[p] (rama a p)%9=8 ∧
    U^[p] (rama a p)+1=9*a*3^p := by
  have e : rama a p+1=9*a*2^p := Nat.sub_add_cancel (by exact (show 0<9*a*2^p by positivity))
  have h : rama a p%9=8 := by rw [mul_assoc] at e;omega
  have d : 2^p∣rama a p+1 := by rw [e];exact dvd_mul_left _ _
  obtain ⟨_,b,c⟩ := asciende h d le_rfl
  refine ⟨h,?_,b,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p) ?_⟩
  · intro i l
    obtain ⟨_,f,g⟩ := asciende h d l.le
    have t : 2^i*2∣2^i*(U^[i] (rama a p)+1) := by
      rw [g,←pow_succ]
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ l) d) _
    have v := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos i)).mp t
    exact (primer_paso f (by omega)).1
  rw [c,e];ring

theorem dos (s : x%9=8) (v : x%8=4) :
    cifra x=3 ∧ cifra (U x)=0 ∧ U (U x)%9=8 ∧ 8*U (U x)=3*x+4 := by
  have o : Sitio x := .inr s
  have h : U x=x/4 := cuatro s (by omega)
  have a : cifra x=3 := by
    obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen o⟩)
    rw [cifra,(concreta f k).2.1]
    cases f <;> simp [tabla,inicio,pos] at s v ⊢ <;> omega
  have b : U x%9=2 ∧ U x%2=1 := by omega
  refine ⟨a,?_⟩
  rw [show 3*x+4=12*U x+4 by omega]
  obtain ⟨f,k,e⟩ := (show ∃ f k, U x = inicio f k from ⟨_,_,origen (sitio o)⟩)
  rw [e] at b ⊢
  rw [cifra,(concreta f k).2.1,(CodexBOchoFilas.avanza f k).1]
  cases f <;> simp [tabla,inicio,fin,pos] at b ⊢ <;> omega

end CodexBElGiroDeCuarentaYSiete
#print axioms CodexBElGiroDeCuarentaYSiete.eleva_menos
#print axioms CodexBElGiroDeCuarentaYSiete.sube
#print axioms CodexBElGiroDeCuarentaYSiete.dos
