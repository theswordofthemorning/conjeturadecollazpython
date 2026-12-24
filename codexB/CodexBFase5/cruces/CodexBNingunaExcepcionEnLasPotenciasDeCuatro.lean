import CodexBUnaSolaExcepcionEnElCorte

/- Codex B · R535. En profundidades pares basta la transferencia dirigida de los prefijos 1 a 10 para cubrir todos los positivos hasta el umbral, con el extremo superior excluido. -/
namespace CodexBNingunaExcepcionEnLasPotenciasDeCuatro
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBMenorContraejemplo (Menor)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (Banda menor llegada avanza paso_uno duplica anteriores grande impar banda indice)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso par doble agrega persiste impar_sufijo antes primero debajo)
open CodexBLaHuellaDelMenorEnLosPrefijos (baja alta unos marca)
open CodexBUnaSolaExcepcionEnElCorte (Cubierto Unos excepcion izquierda derecha finita inferior)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem relevo (t : Menor n) (h : n=Unos d) (v : n%3=1) :
    Primera d ∧ Falla d ((4*n-1)/3-2*2^d) := by
  let y := (4*n-1)/3
  have r := grande t
  have m : T y=2*n := by
    unfold T y
    split_ifs <;> omega
  unfold Unos at h
  have f : Falla d (y-2*2^d) := by
    have u : 3*y=4*n-1 := by unfold y;omega
    refine ⟨by omega,by omega,anteriores t (by omega) (by omega),?_⟩
    rw [show 2*2^d+(y-2*2^d)=y by omega,paso_uno,m,doble]
    exact t.2.1
  exact ⟨primero t ⟨_,f⟩ (by omega),f⟩

theorem cuatro (k : ℕ) : 2^(2*k)%3=1 := by
  rw [pow_mul,Nat.pow_mod]
  norm_num

theorem resto (k : ℕ) : Unos (2*k)%3=1 := by
  have := cuatro k
  unfold Unos
  omega

theorem exacto (k : ℕ) : Paso (2*k) ↔ Cubierto (2*k) := by
  refine ⟨fun h x l u=>?_,izquierda⟩
  by_contra e
  obtain ⟨n,v⟩ := menor (fun f=>e (f x l))
  have b := v.2.2 x l e
  have t := excepcion v h (show n<3*2^(2*k) by omega)
  have s : n%3=1 := by rw [t];exact resto k
  exact (par _).mp h (relevo v t s).1.1

theorem ventana (k : ℕ) :
    (∀ i, 0 < i → i<4^k → LlegaA1 (4^k+i) → LlegaA1 (2*4^k+i)) ↔
    ∀ n, 0<n → n<3*4^k → LlegaA1 n := by
  have h := exacto k
  unfold Cubierto Paso at h
  rwa [pow_mul,show (2:ℕ)^2=4 by decide] at h

theorem conjetura : Collatz ↔ ∀ H, ∃ k≥H, Paso (2*k) := by
  constructor
  · intro g H
    exact ⟨H,le_rfl,(exacto _).mpr (fun _ t _=>g _ t)⟩
  intro h
  apply CodexBUnaSolaExcepcionEnElCorte.conjetura.mpr
  intro H
  obtain ⟨k,l,v⟩ := h H
  exact ⟨2*k,by omega,v⟩

end CodexBNingunaExcepcionEnLasPotenciasDeCuatro
#print axioms CodexBNingunaExcepcionEnLasPotenciasDeCuatro.relevo
#print axioms CodexBNingunaExcepcionEnLasPotenciasDeCuatro.cuatro
#print axioms CodexBNingunaExcepcionEnLasPotenciasDeCuatro.resto
#print axioms CodexBNingunaExcepcionEnLasPotenciasDeCuatro.exacto
#print axioms CodexBNingunaExcepcionEnLasPotenciasDeCuatro.ventana
#print axioms CodexBNingunaExcepcionEnLasPotenciasDeCuatro.conjetura
