/- Combinar los descartes con el corte de 21 posiciones y las clases pendientes. -/
import ExcepcionesRama
import CorteFases

namespace PlazoRama
open Salidas Copa SieteRelojes Segunda PruebaM PodaM

def Raiz (w : Nat) := w%9≠2
def Resta (w : Nat) := Raiz w ∧ ∃ i, i<21 ∧ FaltaQ (destino w i)

theorem veintiuna : CotaRama.Ley ↔
    ∀ w, Raiz w → ∀ i, i<21 → FaltaQ (destino w i) → Banda.Acierto (Q (destino w i)) := by
  constructor
  · exact fun h _ _ _ _ _ => Segunda.criterio.mp h _
  intro h
  apply CadenaFases.veintiuna.mpr
  intro w hw i hi
  rw [Segunda.permanece]
  by_cases he : Exito (escalaQ (destino w i)) 1 (Q (destino w i))
  · exact ⟨1,by decide,by decide,(cert he).junta⟩
  exact h w hw i hi he

theorem solo_raices : CotaRama.Ley ↔
    ∀ w, Resta w → ∀ i, i<21 → Banda.Acierto (Q (destino w i)) := by
  constructor
  · exact fun h _ _ _ _ => Segunda.criterio.mp h _
  exact fun h => veintiuna.mpr (fun w hw i hi he => h w ⟨hw,i,hi,he⟩ i hi)

theorem ceros {n : Nat} (hn : 13≤n) (hz : n%4=0) : Pendiente (A n) := by
  unfold Pendiente Debuta A
  refine ⟨by omega,by omega,?_,by omega,?_⟩
  · rintro ⟨k,d,m,hk,he⟩
    have h1 : ∀ t ∈ pares, 7≤t.1 := by decide +kernel
    have h2 : 7≤k := h1 (k,d) hk
    have h3 : 2^2 ∣ 2^(k-2)*(2*m+1) :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
    rw [← he] at h3
    omega
  simp only [List.mem_cons,List.not_mem_nil]
  rintro (h|h|h|h|h) <;> first | contradiction | omega

theorem fija (w d : Nat) : destino w d=destino 0 d+9^d*w := by
  rw [afin,Nat.pow_mul]

theorem casilla_cero (n : Nat) :
    destino 0 n/2%4=n%4 := by
  have hr := Banda.periodo 1 n 2
  have hh := escala 0 n
  have hs : ∀ j : Fin 4, 9^j.val%32=1+8*j.val := by decide +kernel
  have ht : 9^(n%4)%32=1+8*(n%4) := hs ⟨n%4,by omega⟩
  simp only [Nat.mul_one] at hr
  change 9^n%32=9^(n%4)%32 at hr
  omega

theorem dos_impares (v : Nat) :
    iterar 3 (destino (8*v) 7)=3^16*v+1345211 ∧
    TresUnos.peso 3 (destino (8*v) 7)=2 ∧
    iterar 3 (8*v)=v ∧ TresUnos.peso 3 (8*v)=0 := by
  have hu (a b : Nat) : TresUnos.peso 3 (a+2^3*b)=TresUnos.peso 3 a := by
    rw [peso_mod,Nat.add_mul_mod_self_left,← peso_mod]
  rw [show destino (8*v) 7=1195742+2^3*(4782969*v) by have := escala (8*v) 7; omega]
  have he : iterar 3 1195742=1345211 ∧ TresUnos.peso 3 1195742=2 := by decide
  have hx : iterar 3 (8*v)=v := Copa.dobles 3 v
  rw [TresUnos.trasladar,hu,he.1,he.2,hx]
  have hm : TresUnos.peso 3 (8*v)=0 := by simpa only [Nat.zero_add,show 2^3=8 by decide,show TresUnos.peso 3 0=0 by decide] using hu 0 v
  rw [hm]
  omega

#print axioms veintiuna
#print axioms solo_raices
#print axioms ceros
#print axioms casilla_cero
#print axioms dos_impares
end PlazoRama
