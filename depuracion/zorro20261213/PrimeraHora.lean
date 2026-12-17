/- Hora de primera llegada de la lista. Se separan el 1 y sus dos
   duplicaciones. No se identifica la espera en 1 con una flecha. -/
import PeriodoTerminal
import SalidaExacta
namespace PrimeraHora
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas
open ParesTerminales PrioridadR
variable {a b s n : Nat}

noncomputable def saldo (s : Nat) := if s=1 then 2 else E s
def Alto (a : Nat) := 2<a ∧ a≠4

theorem diferencia (h : Llega a) (q : Llega (a/2)) (p : a%2=1)
    (v : ∃ F, FinImpar a F ∧ F%4=1) (k : 2<a/2) : E a=E (a/2)+1 := by
  rw [show a=2*(a/2)+1 by omega] at v
  obtain ⟨F,f,d⟩ := InversaHuellas.mitad.mp v
  have l : 3<F := by
    obtain ⟨r,u,e,o,rfl⟩ := f
    have x := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) r)
    omega
  have y : FinImpar a (3*F) := by
    obtain ⟨r,u,e,o,rfl⟩ := f
    exact ⟨r+1,u,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,o,
      by rw [Nat.pow_succ',Nat.mul_assoc]⟩
  obtain ⟨x,_,i⟩ := ParesTerminales.racha h y
  obtain ⟨z,_,j⟩ := ParesTerminales.racha q f
  have m := sigue x
  have w := sigue z
  rw [show T (3*F-1)=(3*F-1)/2 by unfold T; split <;> omega] at m
  rw [show T (F-1)=(F-1)/2 by unfold T; split <;> omega] at w
  have t := ParesTerminales.paso w (by omega)
  rw [if_neg (by omega),show T ((F-1)/2)=(3*F-1)/2/2 by unfold T; split <;> omega] at t
  rw [i (by omega),j l,ParesTerminales.par x (by omega) (by omega),
      ParesTerminales.par m (by omega) (by omega),ParesTerminales.par z (by omega) (by omega)]
  omega

theorem tres (h : Llega 3) : E 3=A 3+saldo (inicial 3) := by
  have v : Baja 3 (3/2) := FechasTerminales.deTres 0
  have e : I 3 0=I 1 1 := im (by decide) (by decide) (by decide) v 0
  rw [(PesoCruces.quieta 1).1] at e
  have b : inicial 3=1 := congrArg Prod.fst e
  have c : 0+A 3=1 := congrArg Prod.snd e
  have t : Cuenta 3 3 := by
    exact Cuenta.salto (a:=3) (d:=3) (by decide) (.salto (a:=5) (d:=3) (by decide)
      (.salto (a:=8) (d:=2) (by decide) (.salto (a:=4) (d:=1) (by decide)
      (.salto (a:=2) (d:=0) (by decide) .uno))))
  rw [ParesTerminales.unica (cuenta h) t,b,saldo,if_pos rfl]
  omega

theorem coste (g : Alto a) (h : Llega a) : E a=A a+saldo (inicial a) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    unfold Alto at g
    by_cases t : Terminal a
    · have e := (fin (by omega) t 0).1
      have v : inicial a=a := congrArg Prod.fst e
      have w : 0+A a=0 := congrArg Prod.snd e
      rw [v,saldo,if_neg (by omega : a≠1)]
      omega
    by_cases r : a%3=2
    · let b := (2*a-1)/3
      have y : 3*b+1=2*a := by unfold b; omega
      have k := (baja h (Or.inr (Or.inr (Or.inl ⟨r,y⟩)))).1
      have l := ih b (by omega) (by unfold Alto; omega) k
      have x := ParesTerminales.paso k (by omega)
      rw [if_neg (by omega),show T b=a by unfold T; split <;> omega] at x
      rw [inversa r y,A,if_neg (by omega : ¬a≤1),if_pos r]
      change E a=A b+saldo (inicial b)
      omega
    by_cases d : a%4=1
    · let b := (3*a+1)/4
      have y : 4*b=3*a+1 := by unfold b; omega
      have k := (baja h (Or.inr (Or.inl ⟨by omega,d,y⟩))).1
      have l := ih b (by omega) (by unfold Alto; omega) k
      have x := ParesTerminales.paso h (by omega)
      have p := sigue h
      have u : T a=2*b := by unfold T; split <;> omega
      rw [u] at p
      rw [if_neg (by omega),u,ParesTerminales.par p (by omega) (by omega),
          show 2*b/2=b by omega] at x
      rw [PrioridadR.doble (by omega) d r,A,if_neg (by omega : ¬a≤1),if_neg r,if_pos d]
      change E a=A b+1+saldo (inicial b)
      omega
    obtain ⟨b,q⟩ := Classical.byContradiction (fun z : ¬∃ b, Baja a b => t fun b h => z ⟨b,h⟩)
    have y : b=a/2 := by unfold Baja at q; omega
    subst b
    by_cases e : a=3
    · subst a; exact tres h
    have k := (baja h q).1
    have p : Alto (a/2) := by unfold Alto; omega
    have l := ih (a/2) (by omega) p k
    have w : E a=E (a/2)+1 := by
      rcases q with y|y|y|y
      · exact ParesTerminales.par h y.1 (by omega)
      · omega
      · omega
      exact diferencia h k y.2.1 y.2.2.2 p.1
    rw [inicial,if_neg (by omega : ¬a≤1),if_neg r,if_neg d,if_pos q,
        A,if_neg (by omega : ¬a≤1),if_neg r,if_neg d,if_pos q]
    omega

theorem flecha (f : Fuente n s) (h : Llega s) :
    saldo s=1+A (18*n+13)+saldo (inicial (18*n+13)) := by
  obtain ⟨v,_,q⟩ := ParesTerminales.racha h (valor f).1
  have g := sigue v
  rw [show T (36*n+27-1)=18*n+13 by unfold T; split <;> omega] at g
  have w := coste (by unfold Alto; omega) g
  have := (valor f).2
  rw [saldo,if_neg (by omega : s≠1),q (by omega),
      ParesTerminales.par v (by omega) (by omega),show (36*n+27-1)/2=18*n+13 by omega]
  omega

inductive FinLista : Nat → Nat → Prop where
  | uno : FinLista 1 0
  | paso {n s j} : Fuente n s → FinLista (inicial (18*n+13)) j →
      FinLista s (1+A (18*n+13)+j)

theorem medir (t : SalidaExacta.Termina inicial s) : ∃ j, FinLista s j := by
  induction t with
  | uno => exact ⟨0,.uno⟩
  | salto f _ ih =>
    obtain ⟨_,v⟩ := ih
    exact ⟨_,.paso f v⟩

theorem llegada {j : Nat} (t : FinLista s j) :
    SalidaExacta.Termina inicial s ∧ saldo s=j+2 := by
  induction t with
  | uno => exact ⟨.uno,by simp [saldo]⟩
  | paso f _ ih =>
    have w := SalidaExacta.Termina.salto f ih.1
    exact ⟨w,by rw [flecha f (SalidaExacta.regresar selector w),ih.2,Nat.add_assoc] <;> omega⟩

def Hora (a i : Nat) := ∃ j, FinLista (inicial a) j ∧ i=A a+j

theorem exacta (g : Alto a) (i : Nat) : Hora a i ↔ Llega a ∧ E a=i+2 := by
  have h := SalidaExacta.reduccion selector (show 0<a by have := g.1; omega)
  constructor
  · rintro ⟨j,v,rfl⟩
    obtain ⟨q,k⟩ := llegada v
    exact ⟨h.mpr q,by rw [coste g (h.mpr q),k,Nat.add_assoc]⟩
  rintro ⟨u,w⟩
  obtain ⟨j,v⟩ := medir (h.mp u)
  have y := (llegada v).2
  have := coste g u
  exact ⟨j,v,by omega⟩
end PrimeraHora
#print axioms PrimeraHora.diferencia
#print axioms PrimeraHora.coste
#print axioms PrimeraHora.flecha
#print axioms PrimeraHora.exacta
