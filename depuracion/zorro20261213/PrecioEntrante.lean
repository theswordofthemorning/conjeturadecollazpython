/- Precio de llegada por residuo. La letra final D permite reutilizar
   las rutas de múltiplos de tres hasta el coste cuatro. -/
import RutasEntrantes
namespace PrecioEntrante
open VecinasPrefijo TerminalesHuella PesoFlechas SeisEntrante OptimoEntrante
open RutasEntrantes

def precio (t : Nat) :=
  if t%3=0 then precioCero t else
  if t%9=4 then 1 else
  if t%9=7 then precioCero ((4*t-1)/3)+1 else
  if t%27=10 then 2 else if t%81=28 then 3 else 4

variable {t x y : Nat}

theorem tope {x : Nat} : precioCero x≤5 := by
  unfold precioCero
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem ultimo (z : t%9=7) : precioCero ((4*t-1)/3)=5 ↔ Extremo t := by
  unfold precioCero Extremo
  split
  · omega
  split
  · omega
  split <;> omega

theorem seis (t : Nat) : precio t=6 ↔ Extremo t := by
  by_cases a : t%9=7
  · rw [precio,if_neg (by omega : t%3≠0),if_neg (by omega : t%9≠4),if_pos a,
        ← ultimo a]
    omega
  have y : ¬Extremo t := by unfold Extremo; omega
  have := tope (x:=t)
  simp only [y,iff_false]
  unfold precio
  rw [if_neg a]
  repeat' first | omega | split

theorem topeSeis (t : Nat) : precio t≤6 := by
  have := tope (x:=t)
  have b := tope (x:=(4*t-1)/3)
  unfold precio
  repeat' first | omega | split

theorem uno (z : t%9=1) (g : 1<t) (h : Terminal t) :
    Entrada t (precio t) := by
  have o := (sello g h).1
  apply termina _ g h
  rw [precio,if_neg (by omega : t%3≠0),if_neg (by omega : t%9≠4),
      if_neg (by omega : t%9≠7)]
  split
  · refine ⟨(4*t-1)/54,?_⟩
    rw [idoble (b:=t) (by omega) (by omega) (by omega) (by omega)]
  split
  · refine ⟨(16*t-7)/162,?_⟩
    rw [idoble (b:=(4*t-1)/3) (by omega) (by omega) (by omega) (by omega),
        idoble (b:=t) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨(8*t+5)/18,?_⟩
  rw [show 18*((8*t+5)/18)+13=4*(2*t+1)+1 by omega,
      dpr (by omega) (by omega),viaV (by omega) (sello g h)]

theorem siete (z : t%9=7) (g : 1<t) (h : Terminal t) :
    Entrada t (precio t) := by
  by_cases b : precioCero ((4*t-1)/3)=5
  · have e := (ultimo z).mp b
    rw [(seis t).mpr e]
    exact exacto e h
  obtain ⟨s,a,f⟩ := previo g h z
  obtain ⟨n,e⟩ := ruta a s b
  rw [precio,if_neg (by omega : t%3≠0),if_neg (by omega : t%9≠4),if_pos z]
  exact termina ⟨n,e.trans (f _)⟩ g h

theorem alcanza (g : 1<t) (h : Terminal t) : Entrada t (precio t) := by
  obtain ⟨a,_⟩ := ((clase (by omega)).mp h).resolve_left (by omega)
  rcases (show t%3=0 ∨ t%9=1 ∨ t%9=4 ∨ t%9=7 by omega) with z|z|z|z
  · rw [precio,if_pos z]
    exact multiplo z g h
  · exact uno z g h
  · rw [precio,if_neg (by omega : t%3≠0),if_pos z]
    exact termina ⟨t/18,by rw [show 18*(t/18)+13=t by omega]⟩ g h
  exact siete z g h

theorem mismo (z : x%81=y%81) : precioCero x=precioCero y := by
  unfold precioCero
  rw [show x%9=y%9 by omega,show x%27=y%27 by omega,z]

theorem periodo (t : Nat) : precio t=precio (t%243) := by
  let y := t%243
  have a : t%81=y%81 := by unfold y; omega
  have b : t%9=y%9 := by omega
  have u : t%9=7 → precioCero ((4*t-1)/3)=precioCero ((4*y-1)/3) := by
    intro g
    apply mismo
    unfold y at *
    omega
  change precio t=precio y
  unfold precio
  rw [mismo a,a,show t%3=y%3 by omega,show t%27=y%27 by omega,b]
  by_cases g : y%9=7
  · rw [u (by omega)]
  rw [if_neg g,if_neg g]

end PrecioEntrante
#print axioms PrecioEntrante.seis
#print axioms PrecioEntrante.alcanza
#print axioms PrecioEntrante.periodo
