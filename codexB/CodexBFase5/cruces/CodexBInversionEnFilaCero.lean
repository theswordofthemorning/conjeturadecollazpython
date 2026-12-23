import CodexBBrechaSinHipotesis
import CodexBArbolLevantado
import CodexBDicotomiaDeLaBola

/- Codex B · Toda inversión está en la fila cero del encuentro.
   En particular el origen del brazo con más impares cabe en
   sus propios bits. Cada traza se puede cortar en su cita. -/
namespace CodexBInversionEnFilaCero
open Salidas (iterar)
open Reinicios (peso)
open CodexBArbolLevantado (Nodo salto eleva baja sube ruta)
open CodexBBrechaSinHipotesis (todos)
open CodexBCosteDelUno (angulo altura)
open CodexBPuntosDeLaCarta (unica)
open CodexBBitsDeLaRed (entero)
open Real
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y X Y z i j w : ℕ}
set_option maxHeartbeats 1600000

theorem log_salto (p : peso i x≤w) :
    log (salto w x i)=altura i x+w*log 3 := by
  unfold salto altura angulo
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub p]
  ring

theorem fila (p : peso i x≤w) (q : peso j y≤w)
    (f : iterar i x=z) (g : iterar j y=z) (t : altura j y<altura i x)
    (e : x≤y) : z<3^w := by
  by_contra! l
  have u : z=z-3^w+3^w*1 := by rw [mul_one,Nat.sub_add_cancel l]
  obtain ⟨a,A,h⟩ := baja (w:=w) (d:= i) (u:=x) ⟨f.trans u,p⟩
  obtain ⟨b,B,k⟩ := baja (w:=w) (d:=j) (u:=y) ⟨g.trans u,q⟩
  have r := (sube A 1).2
  have v := (sube B 1).2
  rw [h,k] at e t
  have T : altura j b<altura i a := by
    unfold altura at t ⊢
    rwa [r,v] at t
  have Q : salto w b j<salto w a i := by
    have c : log (salto w b j)<log (salto w a i) := by
      rw [log_salto B.2,log_salto A.2];exact add_lt_add_left T _
    exact_mod_cast (log_lt_log_iff (by unfold salto;positivity)
      (by unfold salto;positivity)).mp c
  exact e.not_gt (CodexBOrdenTotalAfin.estricto (todos _) (ruta B) (ruta A) Q (by decide : 0<1))

theorem cabe (g : iterar i x<3^peso i x) : x<2^i := by
  have c := (BasesPadres.cota i x).trans_lt (Nat.mul_lt_mul_of_pos_left g (by positivity))
  rw [mul_comm (2^i)] at c
  exact Nat.lt_of_mul_lt_mul_left c

theorem origen (g : iterar i x = iterar j y) (t : altura j y<altura i x)
    (e : x≤y) : (peso j y≤peso i x → x<2^i) ∧ (peso i x≤peso j y → y<2^j) :=
  ⟨fun q=>cabe (fila le_rfl q rfl g.symm t e),fun p=>cabe (fila p le_rfl g rfl t e)⟩

theorem identifica (g : iterar i x = iterar j y) (G : iterar i X = iterar j Y)
    (t : altura j y<altura i x) (e : x≤y) (E : X≤Y)
    (p : ∀ k ≤ i, peso k x=peso k X) (q : ∀ k≤j, peso k y=peso k Y) :
    x=X ∧ y=Y := by
  have a := origen g t e
  have b := origen G (by unfold altura at t ⊢;rwa [←p i le_rfl,←q j le_rfl]) E
  rw [←p i le_rfl,←q j le_rfl] at b
  have U := entero p
  have V := entero q
  rcases le_total (peso j y) (peso i x) with l|l
  · unfold Nat.ModEq at U
    rw [Nat.mod_eq_of_lt (a.1 l),Nat.mod_eq_of_lt (b.1 l)] at U
    exact ⟨U,unica V (by rw [←g,U,G])⟩
  unfold Nat.ModEq at V
  rw [Nat.mod_eq_of_lt (a.2 l),Nat.mod_eq_of_lt (b.2 l)] at V
  exact ⟨unica U (by rw [g,V,←G]),V⟩

theorem vuelta (f : iterar i x=x) (p : 0 < i) : x<3^peso i x :=
  CodexBArbolLevantado.ciclo (todos _) p f

end CodexBInversionEnFilaCero
#print axioms CodexBInversionEnFilaCero.fila
#print axioms CodexBInversionEnFilaCero.origen
#print axioms CodexBInversionEnFilaCero.identifica
#print axioms CodexBInversionEnFilaCero.vuelta
