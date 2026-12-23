import CodexBBarrera255

/- Codex B · Dos transiciones distintas del 27 al 255. Ambas se
   fijan con techos enteros, sin censar sus valores intermedios. -/
namespace CodexBCambio27
open Salidas Reinicios CodexBRecordFinito CodexBCabezaRecord CodexBPrimeroPrecio
open CodexBBarrera255 CodexBPrefijosPrecio CodexBUnaPrecio CodexBPrimerExceso
open CodexBFranja CodexBParejaPrecio
variable {x N j : ℕ}

def MenorSalida (N x : ℕ) := 0<x ∧ (∃ i, N< iterar i x) ∧
  ∀ y, 0<y → y<x → ∀ i, iterar i y≤N

theorem fisico27 (l : 80≤N) (h : N<4616) : MenorSalida N 27 :=
  ⟨by decide,⟨45,by rwa [h27.1]⟩,fun _ _ f i=>(chica f i).trans l⟩

theorem h8 : iterar 8 255=6560 ∧ peso 8 255=8 := by decide +kernel

theorem fisico255 (l : 4616≤N) (h : N<6560) : MenorSalida N 255 :=
  ⟨by decide,⟨8,by rwa [h8.1]⟩,fun _ _ f i=>by have := ventana f i;omega⟩

theorem manda8 : Dirige 255 8 := by
  have r := CodexBTestigoPrecio.maximo h8.2 (by decide)
  have s := CodexBArbolCima.fin (CodexBRecordPrecio.llega (by decide : 0<255) r (b:=6559) h8.1)
  apply impares (P:=6560) _ h8.1 (by decide) h8.2 (by decide)
  refine ⟨by decide,by decide,s,?_⟩
  intro z _ h g
  obtain ⟨i,f,_⟩ := hasta g
  have := ventana h i
  omega

set_option maxHeartbeats 1800000

theorem entra27 : Acepta 4265 27 := by
  refine ⟨by decide,by decide,45,?_,manda27⟩
  unfold Cruce
  decide +kernel

theorem entra255 : Acepta 6535 255 := by
  refine ⟨by decide,by decide,8,?_,manda8⟩
  unfold Cruce
  decide +kernel

theorem fuera (p : Acepta 4266 x) : 255≤x := by
  by_contra! f
  obtain ⟨a,l,j,t,r⟩ := p
  have h := (limites a l t rfl).1
  have e := (ventana f j).resolve_left h.not_ge
  obtain ⟨rfl,rfl⟩ := unica r manda27 (e.trans h27.1.symm)
  have q := t.1
  rw [h27.2] at q
  exact (by decide +kernel : ¬2^45*4266<3^33*27) q

theorem primero27 (l : 80≤N) (h : N≤4265) : V N=27 ∧ F N=27 := by
  have g := aceptado (by omega : 3≤N)
  have w := cota (decrece entra27 (by omega : 27≤N) h)
  obtain ⟨i,e,_⟩ := hasta (lectura g).2.1.2.2.1
  have b := CodexBParejaPrecio.alto g
  have a := (companero N).2
  have t : 27≤F N := by
    by_contra! u
    exact (l.trans_lt b).not_ge (e ▸ chica u i)
  omega

theorem primero255 (l : 4266≤N) (h : N≤6535) : V N=255 ∧ F N=255 := by
  have g := aceptado (by omega : 3≤N)
  have w := cota (decrece entra255 (by omega : 255≤N) h)
  have t : 255≤V N := fuera (decrece g (by omega) l)
  have c : V N=255 := by omega
  rw [c] at g
  obtain ⟨i,e,_⟩ := hasta (lectura g).2.1.2.2.1
  have b := CodexBParejaPrecio.alto g
  refine ⟨c,le_antisymm ((companero N).2.trans c.le) ?_⟩
  unfold F
  rw [c]
  by_contra! f
  have p := ventana f i
  have z : sitio N 255=4616 := by omega
  have u := (cruce g).2
  have := (unica u manda27 (z.trans h27.1.symm)).1
  omega

end CodexBCambio27

#print axioms CodexBCambio27.fisico27
#print axioms CodexBCambio27.fisico255
#print axioms CodexBCambio27.primero27
#print axioms CodexBCambio27.primero255

