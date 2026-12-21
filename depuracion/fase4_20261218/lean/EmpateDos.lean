import ImponeDos
import CambioPar

/- El empate forzado ya se ha alcanzado al terminar la parte que
   se cuenta, aunque la ruta esté comparada al final de otro bloque. -/
namespace FinalDos
open Salidas Reinicios PrefijosPar
variable {k d a x y n g V p q : ℕ}

theorem paso_cero (h : g+peso n x ≤ peso n y) :
    ∃ i≤n, g+peso i x=peso i y := by
  induction n with
  | zero =>
    simp only [peso] at h
    exact ⟨0,le_rfl,by simp [peso];omega⟩
  | succ n ih =>
    by_cases e : g+peso n x ≤ peso n y
    · obtain ⟨i,b,t⟩ := ih e
      exact ⟨i,by omega,t⟩
    · refine ⟨n+1,le_rfl,?_⟩
      rw [incrementa,incrementa] at h ⊢
      omega

def condicion (n k d a g x y : ℕ) :=
  let l := n+(d+a)
  let V := iterar l x
  3^k ∣ V+2 ∧ iterar l y=V ∧
    peso l x=peso n x+(k+a) ∧ g+peso l x=peso l y

theorem antes_del_final (h : primero k d) (v : condicion n k d a g x y) :
    ∃ i≤n, g+peso i x=peso i y :=
  paso_cero (alineacion h v.1 v.2.1 v.2.2.1 v.2.2.2)

def pierden (n k d a g x p y q : ℕ) (b : Serie) (w : ℤ) :=
  {u : Serie | Admitido n b u ∧ u n=w ∧
    ∃ t, Comun u (registro x p t) n ∧ condicion n k d a g (x+p*t) (y+q*t)}

theorem cota_final (h : primero k d) (hp : p%2=1) (hq : q%2=1)
    (n a g x y : ℕ) (b : Serie) (w : ℤ) :
    (pierden n k d a g x p y q b w).ncard ≤ (superiores n b (w+g)).ncard := by
  refine le_trans ?_ (PrefijosPar.cota n x y hp hq b (g:ℤ) w)
  apply Set.ncard_le_ncard _ ((finitos n).subset (fun _ h => h.1.1))
  rintro u ⟨l,v,t,f,c⟩
  obtain ⟨i,e,r⟩ := antes_del_final h c
  refine ⟨l,v,t,f,i,e,?_⟩
  unfold registro
  omega

#print axioms paso_cero
#print axioms antes_del_final
#print axioms cota_final
end FinalDos
