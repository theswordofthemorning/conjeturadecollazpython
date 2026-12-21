import SumaAltas

/- La existencia de una elección empieza donde sea preciso para un m
   individual. La ley global admite cualquier elección fija en cada m.
   Se explicitan los dos datos de fuera de la formalización. -/
namespace LeyAltas
open Finset Salidas PrimeraAfin CuentaRamas PanelAfin LeyAfin BandasPrecio
open PasosFase (Exito tantas)
open IgualdadIdentitaria
variable {m H J k : ℕ} {s : Finset ℕ}

def filas (m : ℕ) := (m+999)/1000

def Elegido (m : ℕ) (s : Finset ℕ) :=
  #s=filas m ∧ ∀ b∈s, 78≤b ∧ Fase b

theorem hay (m k : ℕ) : ∃ s, Elegido m s ∧ ∀ b∈s, k<b ∧ b≤k+77+13606*filas m := by
  obtain ⟨s,n,h⟩ := tantas (k+77) (filas m)
  refine ⟨s,⟨n,?_⟩,?_⟩ <;> intro b hb <;> obtain ⟨p,a,c⟩ := h b hb
  · exact ⟨by omega,c⟩
  · exact ⟨by omega,a⟩

theorem vuelve (alto : Altos) (hm : 2^71≤m) (e : Elegido m s)
    (p : Exito m s) : Tiene m := by
  obtain ⟨H,J,g⟩ := p
  have c := e.1
  unfold filas at c
  exact ⟨H,J,SumaAltas.mayoria alto hm e.2 dvd_rfl (by omega) g⟩

theorem exacto (alto : Altos) (hm : 2^71≤m) :
    Tiene m ↔ ∃ s, Elegido m s ∧ Exito m s := by
  constructor
  · intro p
    obtain ⟨H,J,K,f⟩ := llenado p
    obtain ⟨s,e,h⟩ := hay m K
    have c := e.1
    unfold filas at c
    exact ⟨s,e,PasosFase.si_lleno (by omega) (H:=H) (J:=J)
      (fun b hb => f b (h b hb).1.le)⟩
  · rintro ⟨s,e,g⟩
    exact vuelve alto hm e g

theorem llega (hm : 3≤m) (e : Elegido m s) (p : LlegaA1 m) : Exito m s := by
  have c := e.1
  unfold filas at c
  apply PasosFase.si_llega hm (by omega)
  · intro b hb
    have g := (e.2 b hb).1
    omega
  obtain ⟨i,z⟩ := p
  obtain ⟨k,b|b⟩ := ColaCeros.abreviado i m
  · exact ⟨k,b.trans z⟩
  · omega

def Base : Prop := ∀ x, 0<x → x<2^71 → LlegaA1 x

theorem padres (alto : Altos) (base : Base) (S : ℕ → Finset ℕ)
    (e : ∀ m, 2^71≤m → Elegido m (S m)) :
    Collatz ↔ ∀ m, 2^71≤m → m%MF ∈ QuinceMenos.pendientes → Exito m (S m) := by
  constructor
  · intro h m hm _
    exact llega (by omega) (e m hm) (h m (by omega))
  · intro z x hx
    obtain ⟨m,hm,f,_⟩ := Raices.existe hx
    have g : m<2^71 := by
      by_contra! u
      have k := hm.1
      obtain ⟨_,r⟩ := Raices.obligado hm (by omega)
      obtain ⟨_,_,b,hb,l,_,_,_,_,a⟩ := vuelve alto u (e m u) (z _ u r)
      exact l.not_ge (hm.2 b hb (QuinceMenos.encuentro a.symm))
    have q := (llega_a_1_iff m).mp (base m hm.1 g)
    exact (llega_a_1_iff x).mpr (identicos_trans f q)

end LeyAltas
#print axioms LeyAltas.hay
#print axioms LeyAltas.exacto
#print axioms LeyAltas.padres
