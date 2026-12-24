import CodexBDelCocienteAUnaFilaDeViajeros

/- Codex B · R611. A un prefijo y una longitud dados corresponde un mismo límite de peso para todas las unidades que quepan con margen. -/
namespace CodexBUnNumeroFijoDeImparesParaTodoDestino
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBTrazo (Trazo junta)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBElSaldoDeImparesAlLlegarAUno (altura saldo traza cruce)
open CodexBLaDesigualdadDeDosRecorridos (intervalo)
open CodexBUnaMarcaQueBajaAlDuplicar (reloj)
open CodexBElErrorDependeDeLosPares (peso_le)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
open CodexBTodosLosColoresBajoCadaPrefijo (coloca)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBLaPruebaDeUnBloqueInverso (Bloque HayBloque prueba prueba_bien)
open CodexBSietePasosPorCadaTresImpares (inverso)
open CodexBElRestoDeUnaRutaInversa (Cola Ruta cero prefijo extiende siguiente)
open CodexBUnCilindroSinCrucesCortos (domina)
open CodexBLaDemoraSobreElLogaritmo (bits demora avance precisa cabe sube)
open CodexBEligeLaDemoraDeUnaRuta (pide margen calendario)
open CodexBUnPrefijoCortoParaRegularLaEscala (Corte hay acerca)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas dentro)
open CodexBDelCocienteAUnaFilaDeViajeros (Fila dobles interior resto fila)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Ajuste (p L q C : ℕ) :=
  ∃ k w, k≤C ∧ w≤C ∧ 0<w ∧ (4*p+1)*3^w<2^k*q ∧ 2^k*q<(4*p+2)*3^w ∧
    ∀ d≥C, ∀ y, y%3≠0 → y<3^w → ∃ t, Franja d w y L t

theorem crece (g : Ajuste p L q C) (f : C≤D) : Ajuste p L q D := by
  obtain ⟨k,w,h,v,l,a,b,r⟩ := g
  exact ⟨k,w,h.trans f,v.trans f,l,a,b,fun d e=>r d (f.trans e)⟩

theorem uno (p L : ℕ) (g : 0<q) : ∃ C, Ajuste p L q C := by
  obtain ⟨W,r⟩ := franjas L
  obtain ⟨k,_,w,s,a,b⟩ := CodexBCualquierCocienteEntero.dentro
    (by omega : 0<4*p+1) g 0 (W+1)
  obtain ⟨H,t⟩ := r w (by omega)
  exact ⟨k+w+H,k,w,by omega,by omega,by omega,a,b,fun d e=>t d (by omega)⟩

theorem finitos (p L M : ℕ) : ∃ C, ∀ q, 0<q → q≤M → Ajuste p L q C := by
  induction M with
  | zero => exact ⟨0,fun _ a b=>by omega⟩
  | succ M ih =>
    obtain ⟨C,h⟩ := ih
    obtain ⟨D,f⟩ := uno p L (by omega : 0<M+1)
    refine ⟨max C D,fun q a b=>?_⟩
    by_cases u : q=M+1
    · subst q
      exact crece f (by omega)
    exact crece (h q a (by omega)) (by omega)

def Desde (p L C : ℕ) :=
  ∀ v, v%3≠0 → ∀ n, bits v+C≤n → ∃ x d w,
    Fila p L n v x d w ∧ w≤C ∧ n≤d+bits v+C ∧ d+bits v≤n+C

theorem universal (p L : ℕ) : ∃ C, Desde p L C := by
  obtain ⟨C,s⟩ := finitos p L (2^(4*p+2+1))
  refine ⟨C+4*p+4,fun v u n a=>?_⟩
  obtain ⟨q,z,f⟩ := hay (by omega : 0<v) (4*p+2)
  obtain ⟨k,w,g,v1,h,b,e,r⟩ := s q f.1 f.2.1.le
  have z1 := f.2.2.1
  have z2 := f.2.2.2.1
  let d := n-(z+2)
  obtain ⟨t,y⟩ := r d (by unfold d;omega) _ (resto u h k) (Nat.mod_lt _ (by positivity))
  obtain ⟨x,l⟩ := fila (acerca f b e) y
  rw [show d+(z+2)=n by unfold d;omega] at l
  exact ⟨x,d+k,w,l,by omega,by unfold d;omega,by unfold d;omega⟩

end CodexBUnNumeroFijoDeImparesParaTodoDestino
#print axioms CodexBUnNumeroFijoDeImparesParaTodoDestino.crece
#print axioms CodexBUnNumeroFijoDeImparesParaTodoDestino.uno
#print axioms CodexBUnNumeroFijoDeImparesParaTodoDestino.finitos
#print axioms CodexBUnNumeroFijoDeImparesParaTodoDestino.universal
