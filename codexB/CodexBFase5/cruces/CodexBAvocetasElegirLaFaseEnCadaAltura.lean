import CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia

/- Codex B · R1099 · Avocetas. Cada longitud admite una altura base H. Al moverla menos de un período se puede elegir la fase del peso en cualquier piso suficientemente alto. -/
namespace CodexBAvocetasElegirLaFaseEnCadaAltura
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasLosImparesDelBorde (fila mas parte final)
open CodexBAvocetasNoVolverAlTramoImpar (salto)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (extremo finito repite)
open CodexBAvocetasOchoPasosYPesoSinCota (Primero primer_ocho primer_nueve)
open CodexBAvocetasLosRelojesDeLasDosFases (Relojes ocho_relojes nueve_relojes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u w x y z H W L U V N : ℕ} {v : Cuatro}
open CodexBAvocetasLaColaDeImparesEnCadaCopia (sube Cola dentro imita sigue llegada)
open CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar (despues cita acierto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres)
open CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia (firma Exacto Par plazo par)
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta)

structure Preparada (L W H : ℕ) : Prop where
  pos : 2≤W
  orden : W≤H
  inicia : ∀h≥H, Racha h W (3^W-1) L

theorem prepara (L : ℕ) : ∃ W H, Preparada L W H := by
  obtain ⟨W,a,H,b,_⟩ := existen L
  refine ⟨W,max W H,a,by omega,?_⟩
  intro h l
  have c := tres (by omega : 1≤W)
  have r : 0<3^W := by positivity
  exact todas (by omega) b (by omega : H≤h) _ (by omega) (by omega)

theorem elige {P : ℕ} (a : e<P) (h : H+P≤d) (W : ℕ) :
    ∃ r n, H≤r ∧ r<H+P ∧ d=r+n ∧ (W+n)%P=e := by
  let m := d-H+W-e
  let j := m%P
  have b : j<P := Nat.mod_lt _ (by omega)
  refine ⟨H+j,d-(H+j),by omega,by omega,by omega,?_⟩
  have c : j+P*(m/P)=m := Nat.mod_add_div m P
  have f : W+(d-(H+j))=e+P*(m/P) := by unfold m at *;omega
  rw [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]

def Serie (d w h W n L i : ℕ) :=
  0 < i ∧ ∀j≤L, Firma d (i+j) w (3^w-1) ∧ Cola h W n (numero 0 1 d (i+j))

theorem forma (g : Preparada L W H) (b : H≤h) (n : ℕ) :
    ∃ i, Serie (h+n) (W+n) h W n L i := by
  obtain ⟨a,r,v⟩ := g.inicia h b
  refine ⟨sube h n a,by unfold sube;omega,fun j l=>?_⟩
  rw [show sube h n a+j=sube h n (a+j) by unfold sube;omega]
  exact ⟨firma (v j l) n,imita (v j l) n⟩

theorem escoge {P : ℕ} (g : Preparada L W H) (a : e<P) (b : 4*(H+P)+3*t+3≤d) :
    ∃ h n i, d=h+n ∧ H≤h ∧ h<H+P ∧ 3*(t+h)+3≤W+n ∧ (W+n)%P=e ∧
      Serie d (W+n) h W n L i := by
  obtain ⟨h,n,c,r,f,s⟩ := elige a (by omega : H+P≤d) W
  obtain ⟨i,l⟩ := forma g c n
  exact ⟨h,n,i,f,c,r,by omega,s,by rwa [f]⟩

end CodexBAvocetasElegirLaFaseEnCadaAltura
#print axioms CodexBAvocetasElegirLaFaseEnCadaAltura.prepara
#print axioms CodexBAvocetasElegirLaFaseEnCadaAltura.elige
#print axioms CodexBAvocetasElegirLaFaseEnCadaAltura.forma
#print axioms CodexBAvocetasElegirLaFaseEnCadaAltura.escoge
