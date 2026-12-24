import CodexBAmpliarTodasLasPrimerasParejas

/- Codex B · R383. Basta copiar un prefijo de 2H letras para que todos los anchos desde la escala hasta H se lean en el mapa de origen. Se transportan los anchos limpios y los cambios. -/
namespace CodexBElZoomHastaCualquierCorte
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
open CodexBAmpliarTodasLasPrimerasParejas (PrimeraEn texto multiplica exacta)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia unica exactamente)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

def Dibuja (x L H : ℕ) (c s : ℕ → ℕ) :=
  ∀ i<2*H, bits x i=copia L c s i

theorem recorta_texto (r : ∀ i<2*H, w i=z i) (l : K≤H) (a : i≤K) (b : j≤K) :
    Igual w i j K ↔ Igual z i j K := by
  unfold Igual
  exact forall_congr' fun t=>forall_congr' fun v=>by rw [r (i+t) (by omega),r (j+t) (by omega)]

theorem coincide_texto (r : ∀ i<2*H, w i=z i) (l : K≤H) :
    PrimeraEn w K i j ↔ PrimeraEn z K i j := by
  have f {y y' : ℕ → ℕ} (p : ∀ i<2*H, y i=y' i)
      (e : PrimeraEn y K i j) : PrimeraEn y' K i j := by
    have b := e.2.1
    refine ⟨e.1,b,(recorta_texto p l (e.1.le.trans b) b).mp e.2.2.1,?_⟩
    intro r t u v k
    exact e.2.2.2 _ _ u v ((recorta_texto p l (by omega) (by omega)).mpr k)
  exact ⟨f r,f (fun i t=>(r i t).symm)⟩

theorem escala (g : Marca L d c) (r : Dibuja x L H c s) (a : L≤K) (b : K≤H) :
    Primera x K I J ↔ ∃ i j, PrimeraEn s (K/L) i j ∧ I = i*L ∧ J=j*L := by
  rw [←texto,coincide_texto r b,exacta g a]

theorem viaje (g : Marca L d c) (r : Dibuja x L H c (bits y)) (a : L≤K) (b : K≤H) :
    Primera x K I J ↔ ∃ i j, Primera y (K/L) i j ∧ I = i*L ∧ J=j*L := by
  simp only [escala g r a b,texto]

theorem limpia (g : Marca L d c) (r : Dibuja x L H c (bits y)) (a : L≤K) (b : K≤H) :
    Separa x K ↔ Separa y (K/L) := by
  constructor
  · intro t
    by_contra e
    obtain ⟨i,j,h⟩ := existe e
    have u := (viaje (I:= i*L) (J:=j*L) g r a b).mpr ⟨i,j,h,rfl,rfl⟩
    exact t _ _ u.1 u.2.1 u.2.2.1
  intro t
  by_contra e
  obtain ⟨i,j,h⟩ := existe e
  obtain ⟨_,_,u,_⟩ := (viaje g r a b).mp h
  exact t _ _ u.1 u.2.1 u.2.2.1

theorem cambios (g : Marca L d c) (r : Dibuja x L H c (bits y)) (a : L≤K) (b : K≤H) :
    Cambio x K ↔ L∣K ∧ Cambio y (K/L) := by
  have e := g.largo
  have p : 0<L := by omega
  constructor
  · intro t
    obtain ⟨i,f⟩ := aparece t
    obtain ⟨u,v,h,_,w⟩ := (viaje g r a b).mp f
    have o := cambia h
    have l : K/L=v := by rw [w,mul_comm,Nat.mul_div_cancel_left _ p]
    exact ⟨⟨v,w.trans (mul_comm _ _)⟩,by rw [l];exact o⟩
  rintro ⟨t,u⟩
  obtain ⟨i,f⟩ := aparece u
  exact cambia ((viaje g r a b (I:= i*L) (J:=K)).mpr ⟨_,_,f,rfl,(Nat.div_mul_cancel t).symm⟩)

end CodexBElZoomHastaCualquierCorte
#print axioms CodexBElZoomHastaCualquierCorte.recorta_texto
#print axioms CodexBElZoomHastaCualquierCorte.coincide_texto
#print axioms CodexBElZoomHastaCualquierCorte.escala
#print axioms CodexBElZoomHastaCualquierCorte.viaje
#print axioms CodexBElZoomHastaCualquierCorte.limpia
#print axioms CodexBElZoomHastaCualquierCorte.cambios
