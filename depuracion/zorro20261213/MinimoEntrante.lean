/- Contraste finito de los residuos levantado a todos los terminales.
   Se usa reducción del núcleo, sin cálculo nativo externo. -/
import PrecioEntrante
namespace MinimoEntrante
open VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas ListaTerminales
open CapasEntrantes TerceraEntrante FlechaDoble UmbralEntrante OptimoEntrante PrecioEntrante

variable {n t x k : Nat}

abbrev Tabla (t : Nat) :=
  (t%9=4 → precio t≤1) ∧
  (t%27=10 ∨ t%9=6 → precio t≤2) ∧
  (t%81=28 ∨ t%9=3 ∨ t%27=18 ∨ t%27=25 → precio t≤3) ∧
  (t%9=1 ∨ t%27=16 ∨ t%81=34 ∨ t%81=54 ∨ t%27=9 ∨ t%27=12 ∨ t%9=4 → precio t≤4)

theorem tabla (t : Nat) : Tabla t := by
  have q : ∀ i : Fin 243, Tabla i.val := by decide +kernel
  have e := q ⟨t%243,Nat.mod_lt _ (by decide)⟩
  simp only [Tabla,Nat.mod_mod_of_dvd t (by decide : 9 ∣ 243),
    Nat.mod_mod_of_dvd t (by decide : 27 ∣ 243),Nat.mod_mod_of_dvd t (by decide : 81 ∣ 243),
    ← periodo t] at e
  exact e

theorem hastaTres (h : I (18*n+13) 1=(t,k)) (p : k≤3) : precio t≤k := by
  have e := congrArg Prod.snd h
  change 1+A (18*n+13)=k at e
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
  · have := (justo (by omega) (by omega) h).1
    exact (tabla t).1 (by omega)
  · have := ((reloj _ _ _).mp h).2
    exact (tabla t).2.1 (by omega)
  have := forma (CapasEntrantes.dos h).1
  unfold Forma at this
  exact (tabla t).2.2.1 (by omega)

theorem cuatro (h : I (18*n+13) 1=(t,4)) : precio t≤4 := by
  obtain ⟨x,u,e⟩ := primera h (by omega)
  obtain ⟨y,v,f⟩ := segunda e (by omega) u
  obtain ⟨z,w,l⟩ := tercera f (by omega) v
  have q : z=t := by
    by_cases a : z=1
    · rw [a,(fin (by decide) (by intro b p; unfold Baja at p; omega) _).1] at l
      exact a.trans (Prod.mk.inj l).1
    have ⟨b,g⟩ := limite w
    exact (justo (by omega) b l).1
  subst z
  exact (tabla t).2.2.2 (w.imp_right fun g => g.imp_right And.right)

theorem menor (p : Entrada t k) : precio t≤k := by
  by_cases z : 5≤k
  · have h := topeSeis t
    by_cases a : precio t=6
    · have := minimo ((seis t).mp a) p
      omega
    omega
  obtain ⟨s,g,b,u⟩ := p
  obtain ⟨n,f⟩ := corresponde (by omega) b (by omega)
  have e := ListaTerminales.unico (Paso.real (U:=libre) 0 trivial f) u
  by_cases a : k=4
  · subst k; exact cuatro e
  exact hastaTres e (by omega)

theorem minimoExacto (g : 1<t) (p : Terminal t) :
    Entrada t (precio (t%243)) ∧ ∀ k, Entrada t k → precio (t%243)≤k := by
  rw [← periodo t]
  exact ⟨alcanza g p,fun _ => menor⟩

def contar (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => contar k i + if i%3≠2 ∧ precio i=k then 1 else 0

theorem clases :
    [contar 1 243,contar 2 243,contar 3 243,contar 4 243,contar 5 243,contar 6 243] =
    [27,36,48,39,10,2] := by decide +kernel

end MinimoEntrante
#print axioms MinimoEntrante.tabla
#print axioms MinimoEntrante.menor
#print axioms MinimoEntrante.minimoExacto
#print axioms MinimoEntrante.clases
